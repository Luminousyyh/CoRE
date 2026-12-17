"""LabPool / LabUpdate: the cRRM candidate pool and optimizer with the study's extra knobs.

Everything not named here is the frozen algorithm (repairs/xrrm_paper_protocol_v2): no-grad exploration of all K
candidates, winner = argmin task loss, all-candidate Q BCE on detached z_H[:,0], same-noise winner replay with gradient,
winner-q>0 halting, EMA over every trainable parameter.

Knobs (all default OFF; with every knob off and the Sudoku scorer, training_step delegates to the frozen code, so the
result is bit-identical to the frozen algorithm):

  anchor_weight lambda > 0   Anchored trajectory. Candidate 0 is the trajectory read out by the single-candidate metric
                             (first@1). In the frozen algorithm it is only trained when it happens to win. Here its
                             same-noise replay is added every step whenever it is NOT the winner:
                                 loss = L(winner) + lambda * mean_i [ winner_i != 0 ] * L(candidate 0 of i) + Q-loss.
                             Rows where candidate 0 already wins are not counted twice. Winner selection, Q labels and the
                             halting rule are unchanged. Winner and anchor are replayed in ONE reasoning_step call because
                             the frozen DynamicSparseEmbedding allows a single differentiable lookup per optimizer step.
  noise_weight_decay w       LabUpdate puts W_H, W_L in their own dense parameter group with this weight decay
                             (the frozen run decays them with the global 1.0; the draft's Table 2 suggests it did not).
  winner_rule                O1 / M1a-M1b. Only the set of chains that receives the task-loss gradient changes: the no-grad
                             exploration, the per-chain losses, the all-candidate Q BCE, winner = argmin (logged, halting,
                             readout) and the halting rule are the same under every rule.
                               "min"    (default) the argmin chain is replayed; with anchor_weight = 0 this is the frozen code.
                               "random" one uniformly drawn chain per example and step. The draw uses a dedicated
                                        torch.Generator seeded from (winner_seed, salt, optimizer update index), so it never
                                        consumes or shifts the global RNG that produces the model noise.
                               "mean"   all K chains are replayed in ONE reasoning_step call with weight 1/K each (the frozen
                                        DynamicSparseEmbedding allows one differentiable lookup per optimizer step); the
                                        replay compute and activation memory are about K times those of "min".
                             Refused with anchor_weight > 0 and with fewer than two candidates.
  replay_checkpoint          V6-5. `trm_ckpt.enable_checkpointing(self)` is installed on this instance (never on the class),
                             so the grad-enabled `L_level` calls of a replay are recomputed in backward instead of being
                             stored. The forward arithmetic, the loss and the optimizer are untouched and `L_level` draws
                             no randomness, so the update is the same update; only the activation memory shrinks. This is
                             what makes the "mean" arm (K chains replayed in one call) fit in 24 GB.
"""
from __future__ import annotations

from dataclasses import dataclass, field, replace as dc_replace

import torch
from torch.nn import functional as F

from .common import REPO, digest  # noqa: F401  (REPO puts the repo and scripts/ on sys.path)
from .scoring import sudoku_score
from .specs import WINNER_RULES
from repairs.xrrm_paper_protocol_v1.protocol import ProtocolError
from repairs.xrrm_paper_protocol_v2.model import CandidatePool, Carry, TrainingStep, validate_batch
from repairs.xrrm_paper_protocol_v2.optimizer import CandidateUpdate


@dataclass
class LabStep(TrainingStep):
    part_losses: dict = field(default_factory=dict)  # name -> detached scalar (logging only)


class LabPool(CandidatePool):
    def __init__(self, inner, config, *, anchor_weight: float = 0.0, score_fn=sudoku_score, constant_b_rows: int | None = None,
                 winner_rule: str = "min", winner_seed: int = 0, replay_checkpoint: bool = False):
        super().__init__(inner, config)
        if anchor_weight < 0:
            raise ProtocolError("anchor_weight must be non-negative")
        if constant_b_rows is not None and (type(constant_b_rows) is not int or constant_b_rows < 1):
            raise ProtocolError("constant_b_rows must be a positive integer or None")
        if winner_rule not in WINNER_RULES:
            raise ProtocolError(f"winner_rule must be one of {WINNER_RULES}")
        if type(replay_checkpoint) is not bool:
            raise ProtocolError("replay_checkpoint must be a bool")
        # E6: with compact episodes the rows of step t number n_t <= B; multiplying the whole step loss (task + Q) by n_t / B turns the
        # per-step mean over n_t rows into a sum over rows divided by the constant B, which is what slot refill computes by construction.
        self.constant_b_rows = constant_b_rows
        self.anchor_weight = float(anchor_weight)
        self.score_fn = score_fn
        self.winner_rule = winner_rule
        self.winner_seed = int(winner_seed)
        self.replay_checkpoint = replay_checkpoint
        self._update_counter = None
        # V6-5: exactly the grad-enabled L_level calls of `reasoning_step` are wrapped; with the flag off the pool never
        # imports trm_ckpt and `L_level` keeps the untouched class method.
        if replay_checkpoint:
            from .trm_ckpt import enable_checkpointing  # local: the default path pays no import and no side effect
            self.replay_checkpoint_handle = enable_checkpointing(self)
        else:
            self.replay_checkpoint_handle = None

    def bind_update_counter(self, fn):
        """O1: `random` seeds its dedicated generator from the current optimizer update index (a resumed run re-draws the same chains)."""
        if not callable(fn):
            raise ProtocolError("the update counter must be callable")
        self._update_counter = fn

    def training_step(self, batch, carry, candidates: int):
        step = self._training_step_unscaled(batch, carry, candidates)
        if self.constant_b_rows is None:
            return step
        n = validate_batch(batch)
        if n > self.constant_b_rows:
            raise ProtocolError("more active rows than the constant B")
        return dc_replace(step, loss=step.loss * (n / self.constant_b_rows))  # logged task_loss and q_loss stay unscaled

    def _draw_replay_index(self, rows: int, candidates: int, device) -> torch.Tensor:
        """O1 'random': one uniform chain index per example, drawn from a generator that never touches the global RNG."""
        if self._update_counter is None:
            raise ProtocolError("winner_rule='random' requires bind_update_counter(...) before the first step")
        update = self._update_counter()
        if type(update) is not int or update < 0:
            raise ProtocolError("the bound update counter must return a non-negative integer")
        value = int(digest({"seed": self.winner_seed, "salt": "winner_rule", "update": update})[:8], 16) % (2 ** 31 - 1)
        generator = torch.Generator(device=device)
        generator.manual_seed(value)
        return torch.randint(0, candidates, (rows,), generator=generator, device=device, dtype=torch.long)

    def _training_step_unscaled(self, batch, carry, candidates: int):
        if self.score_fn is sudoku_score and self.anchor_weight == 0.0 and self.winner_rule == "min":
            return super().training_step(batch, carry, candidates)  # the frozen code path, unchanged
        if not self.training or not torch.is_grad_enabled():
            raise ProtocolError("training_step requires train mode and enabled autograd")
        if type(candidates) is not int or candidates < 1:
            raise ProtocolError("positive integer candidate count required")
        if self.winner_rule != "min":
            if self.anchor_weight > 0:
                raise ProtocolError("winner_rule other than 'min' cannot be combined with anchor_weight > 0")
            if candidates < 2:
                raise ProtocolError("winner_rule other than 'min' needs at least two candidates")
        n = validate_batch(batch)
        expected = (n * candidates, self.inner.config.seq_len + self.inner.puzzle_emb_len, self.config.hidden_size)
        if carry.z_H.shape != expected or carry.z_L.shape != expected:
            raise ProtocolError("carry shape must equal compact active rows times candidates")
        if self.inner.puzzle_emb.local_weights is not None:
            raise ProtocolError("finish previous winner replay optimizer update before next step")
        expanded = {k: v.repeat_interleave(candidates, dim=0) for k, v in batch.items()}
        noise = self.sample_noise(carry)
        with torch.no_grad():
            exploration, logits, _ = self.reasoning_step(carry, expanded, noise)
            losses, correct = self.score_fn(logits, expanded)
            losses, correct = losses.view(n, candidates), correct.view(n, candidates)
            winner = losses.argmin(-1)
        q = self.inner.q_head(exploration.z_H[:, 0].detach()).float()[..., 0].view(n, candidates)
        q_loss = F.binary_cross_entropy_with_logits(q, correct.float())
        base = torch.arange(n, device=winner.device) * candidates

        # O1: only this block (which chains are replayed) depends on winner_rule.
        if self.winner_rule == "min":
            row_sets = [base + winner]
            names, weights = ["winner"], [1.0]
            anchored = self.anchor_weight > 0 and candidates > 1
            if anchored:
                row_sets.append(base.clone())  # candidate 0 of every example
                names.append("anchor")
                weights.append(self.anchor_weight)
        elif self.winner_rule == "random":
            row_sets, names, weights, anchored = [base + self._draw_replay_index(n, candidates, winner.device)], ["replayed"], [1.0], False
        else:  # "mean": all K chains in ONE differentiable call, each with weight 1/K
            row_sets, names, weights, anchored = ([base + k for k in range(candidates)], ["mean_over_chains"],
                                                  [1.0 / candidates] * candidates, False)
        z_H = torch.cat([carry.z_H[r] for r in row_sets]).detach()
        z_L = torch.cat([carry.z_L[r] for r in row_sets]).detach()
        replay_noise = [(torch.cat([eh[r] for r in row_sets]), torch.cat([el[r] for r in row_sets])) for eh, el in noise]
        parts = len(row_sets)
        big = {k: torch.cat([v] * parts) for k, v in batch.items()}
        _, replay, _ = self.reasoning_step(Carry(z_H, z_L), big, replay_noise)
        per_row = self.score_fn(replay, big)[0].view(parts, n)
        part_means = [per_row[0].mean()]
        if anchored:
            not_won = (winner != 0).to(per_row.dtype)
            part_means.append((per_row[1] * not_won).sum() / n)
        elif self.winner_rule == "mean":
            part_means = [per_row[k].mean() for k in range(parts)]
        task_total = sum(w * m for w, m in zip(weights, part_means))
        # O1: "min" keeps the code_v5 line verbatim (part 0 only), so an anchored log is bit-identical to code_v5; only
        # the rules that replay several parts on purpose ("random" has one part, "mean" has K) report the worst part.
        if self.winner_rule == "min":
            error = float((replay[:n].detach().float() - logits[row_sets[0]].float()).abs().max())
        else:
            error = max(float((replay[i * n:(i + 1) * n].detach().float() - logits[r].float()).abs().max())
                        for i, r in enumerate(row_sets))
        if not bool(torch.isfinite(logits).all()) or not bool(torch.isfinite(q).all()):
            raise FloatingPointError("non-finite exploration / halting scores")
        if self.winner_rule == "mean":
            task_logged, logged = task_total, {names[0]: task_total.detach()}  # the logged task loss is the optimised mean
        else:
            task_logged, logged = part_means[0], {nm: m.detach() for nm, m in zip(names, part_means)}
        return LabStep(task_total + q_loss, task_logged, q_loss, exploration, winner,
                       q.detach().gather(1, winner[:, None]).squeeze(1), correct, error, part_losses=logged)


class LabUpdate(CandidateUpdate):
    """CandidateUpdate with an optional separate weight decay for the learned noise matrices."""

    def __init__(self, pool, config, *, initial_update: int = 0, noise_weight_decay: float | None = None):
        super().__init__(pool, config, initial_update=initial_update)
        self.noise_weight_decay = noise_weight_decay
        if noise_weight_decay is not None:
            if noise_weight_decay < 0:
                raise ProtocolError("noise_weight_decay must be non-negative")
            noise = [pool.noise_W_H, pool.noise_W_L]
            noise_ids = {id(p) for p in noise}
            others = [p for p in pool.parameters() if p.requires_grad and id(p) not in noise_ids]
            self.dense = type(self.dense)([{"params": others}, {"params": noise, "weight_decay": float(noise_weight_decay)}],
                                          lr=0.0, betas=config.betas, weight_decay=config.weight_decay)

    def state_dict(self):
        out = super().state_dict()
        out["noise_weight_decay"] = self.noise_weight_decay
        return out

    SCHEDULE_FIELDS = ("total_updates", "warmup_updates", "lr", "puzzle_emb_lr", "lr_min_ratio")

    def load_state_dict(self, state, *, finetune: bool = False):
        """finetune=True accepts a frozen run's optimizer state when only `total_updates` differs (the frozen schedule has
        lr_min_ratio = 1, i.e. constant lr after warm-up, so a longer horizon does not change any learning rate)."""
        if state.get("noise_weight_decay") != self.noise_weight_decay:
            raise ProtocolError("noise_weight_decay differs between checkpoint and run")
        if finetune:
            if self.noise_weight_decay is not None:
                raise ProtocolError("fine-tuning a frozen checkpoint keeps the single dense parameter group")
            saved = state.get("schedule", {})
            current = {name: getattr(self.config, name) for name in self.SCHEDULE_FIELDS}
            if any(saved.get(name) != current[name] for name in self.SCHEDULE_FIELDS if name != "total_updates"):
                raise ProtocolError("fine-tune schedule differs from the frozen schedule beyond total_updates")
            if current["lr_min_ratio"] != 1.0:
                raise ProtocolError("horizon change is only learning-rate neutral when lr_min_ratio == 1")
            state = dict(state, schedule=current)
        super().load_state_dict(state)


@torch.no_grad()
def noise_stats(pool) -> dict:
    """Table-2 style statistics of the learned perturbation matrices."""
    out = {}
    for name in ("noise_W_H", "noise_W_L"):
        w = getattr(pool, name).detach().float()
        d = torch.diagonal(w)
        out[name] = {"diag_mean": float(d.mean()), "diag_std": float(d.std()),
                     "offdiag_fro_over_sqrt_n": float((w - torch.diag(d)).norm() / w.shape[0] ** 0.5),
                     "fro_over_sqrt_n": float(w.norm() / w.shape[0] ** 0.5)}
    return out
