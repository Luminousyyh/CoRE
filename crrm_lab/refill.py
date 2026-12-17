"""TRM-style batching for the cRRM candidate pool ("refill").

Why: the official TRM trainer (pretrain.py:289-305, trm.py:249-297) keeps B slots alive across optimizer updates. Every update
runs ONE supervision step for all B slots, draws a fresh stream batch, and only the slots that halted last step take their
row from it (the rows for still-running slots are discarded). Loss is sum/B with B constant. The frozen cRRM runner instead
runs a compact episode (halted rows are removed and never refilled, loss = mean over the remaining rows), so late
supervision steps see very few rows.

RefillState reproduces the TRM semantics around the UNCHANGED per-step kernel `pool.training_step`:
  * all B slots take part in every update, so the existing means over B (task) and B*K (Q) are the constant-B normalisation;
  * a halted slot gets a new example and K new random initial states (cRRM's Z0 ~ N(0, 1));
  * a slot halts after `max_steps` supervision steps, or when its pre-update winner q > 0, subject to optional
    halt exploration (probability p: the slot may not halt before a uniformly random minimum step in [2, max_steps]),
    exactly as TRM does (p = 0.1 there; the frozen cRRM run used 0).
"""
from __future__ import annotations

import torch


class RefillState:
    def __init__(self, pool, *, batch_size: int, candidates: int, max_steps: int, halt_exploration_prob: float, device,
                 continue_prob: float = 0.0):
        if not 0.0 <= halt_exploration_prob <= 1.0:
            raise ValueError("halt_exploration_prob must lie in [0, 1]")
        if not 0.0 <= continue_prob < 1.0:
            raise ValueError("continue_prob must lie in [0, 1)")
        self.pool, self.B, self.K = pool, batch_size, candidates
        self.max_steps, self.p_explore, self.device = max_steps, halt_exploration_prob, torch.device(device)
        # D1 (E2): a slot whose pre-update winner has q > 0 keeps running with this probability instead of halting (0 = TRM refill as before)
        self.p_continue = continue_prob
        self.data = None
        self.carry = None
        self.steps = torch.zeros(batch_size, dtype=torch.int64, device=self.device)
        self.halted = torch.ones(batch_size, dtype=torch.bool, device=self.device)
        self.fresh_examples = 0  # cumulative number of examples that entered a slot (exposure ledger)

    # ------------------------------------------------------------------ one optimizer update
    def step(self, new_batch: dict, update) -> dict:
        B, K, dev = self.B, self.K, self.device
        new_batch = {k: v.to(dev) for k, v in new_batch.items()}
        halted = self.halted
        if self.data is None:
            self.data = {k: v.clone() for k, v in new_batch.items()}
        else:
            for k, v in new_batch.items():
                mask = halted.view((-1,) + (1,) * (v.ndim - 1))
                self.data[k] = torch.where(mask, v, self.data[k])
        n_new = int(halted.sum())
        self.fresh_examples += n_new
        if self.carry is None:
            self.carry = self.pool.initial_carry(B * K, dev)
        elif n_new:
            fresh = self.pool.initial_carry(n_new * K, dev)
            rows = halted.repeat_interleave(K).nonzero().squeeze(1)
            self.carry.z_H[rows] = fresh.z_H
            self.carry.z_L[rows] = fresh.z_L
        self.steps = torch.where(halted, torch.zeros_like(self.steps), self.steps)

        result = self.pool.training_step(self.data, self.carry, K)
        winning_q = result.winning_q.detach().clone()
        receipt = update(result)
        self.carry = result.exploration_carry  # every candidate of every slot is retained
        self.steps = self.steps + 1
        solved = winning_q > 0
        continued = torch.zeros_like(solved)
        if self.p_continue > 0:  # no random number is drawn when off, so every spec that predates E2 keeps its random stream
            continued = solved & (torch.rand(B, device=dev) < self.p_continue)
        halt = (self.steps >= self.max_steps) | (solved & ~continued)
        if self.p_explore > 0:
            explore = torch.rand(B, device=dev) < self.p_explore
            min_steps = explore.to(torch.int64) * torch.randint(2, self.max_steps + 1, (B,), device=dev)
            halt = halt & (self.steps >= min_steps)
        self.halted = halt
        return {"fresh": n_new, "halted_next": int(halt.sum()),
                "mean_steps_of_halted": float(self.steps[halt].float().mean()) if bool(halt.any()) else float("nan"),
                "halted_by_q": int((halt & (winning_q > 0)).sum()),
                "continued": int((continued & (self.steps < self.max_steps)).sum()),
                "task_loss": float(result.task_loss.detach()), "q_loss": float(result.q_loss.detach()),
                "replay_err": float(result.replay_max_abs_error), "receipt": receipt}

    # ------------------------------------------------------------------ persistence
    def state_dict(self):
        cpu = lambda t: t.detach().cpu().clone()  # noqa: E731
        return {"data": None if self.data is None else {k: cpu(v) for k, v in self.data.items()},
                "z_H": None if self.carry is None else cpu(self.carry.z_H),
                "z_L": None if self.carry is None else cpu(self.carry.z_L),
                "steps": cpu(self.steps), "halted": cpu(self.halted), "fresh_examples": self.fresh_examples,
                "B": self.B, "K": self.K, "max_steps": self.max_steps, "p_explore": self.p_explore,
                "p_continue": self.p_continue}

    def load_state_dict(self, state):
        for key, value in (("B", self.B), ("K", self.K), ("max_steps", self.max_steps), ("p_explore", self.p_explore)):
            if state[key] != value:
                raise ValueError(f"refill state mismatch: {key}")
        if state.get("p_continue", 0.0) != self.p_continue:
            raise ValueError("refill state mismatch: p_continue")
        dev = self.device
        self.data = None if state["data"] is None else {k: v.to(dev) for k, v in state["data"].items()}
        if state["z_H"] is None:
            self.carry = None
        else:
            from repairs.xrrm_paper_protocol_v2.model import Carry
            self.carry = Carry(state["z_H"].to(dev), state["z_L"].to(dev))
        self.steps, self.halted = state["steps"].to(dev), state["halted"].to(dev)
        self.fresh_examples = int(state["fresh_examples"])
