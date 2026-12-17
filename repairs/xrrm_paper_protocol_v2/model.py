"""Algorithm 1/2/3, without importing or monkeypatching the frozen pilot."""
from __future__ import annotations

from contextlib import nullcontext
from dataclasses import dataclass
import importlib
from pathlib import Path
import sys

import torch
from torch import nn
from torch.nn import functional as F

from repairs.xrrm_paper_protocol_v1.protocol import Config, ProtocolError, sha256_file


@dataclass
class Carry:
    z_H: torch.Tensor
    z_L: torch.Tensor

    def select(self, rows):
        return Carry(self.z_H[rows].detach(), self.z_L[rows].detach())


def token_loss(logits, labels):
    """Float64 stablemax, valid-token mean, one Sudoku label per example."""
    if logits.shape[:-1] != labels.shape or labels.dtype not in (torch.int32, torch.int64):
        raise ProtocolError("logit/label shape or integer label dtype mismatch")
    mask = labels != -100
    if not bool(mask.any(-1).all()):
        raise ProtocolError("all-ignored examples must be removed as padding, not scored correct")
    if not bool(torch.isfinite(logits).all()):
        raise FloatingPointError("non-finite logits")
    valid = labels[mask]
    if bool(((valid < 0) | (valid >= logits.shape[-1])).any()):
        raise ProtocolError("target token outside vocabulary")
    x = logits.to(torch.float64)
    log_scale = torch.where(x < 0, -torch.log1p((-x).clamp_min(0)), torch.log1p(x.clamp_min(0)))
    log_probs = log_scale - torch.logsumexp(log_scale, dim=-1, keepdim=True)
    selected = log_probs.gather(-1, torch.where(mask, labels, 0).long().unsqueeze(-1)).squeeze(-1)
    return -torch.where(mask, selected, 0).sum(-1) / mask.sum(-1)


def validate_batch(batch, *, labels_required=True):
    required = {"inputs", "puzzle_identifiers"} | ({"labels"} if labels_required else set())
    if not isinstance(batch, dict) or not required.issubset(batch):
        raise ProtocolError("inputs/puzzle_identifiers and training labels required")
    inputs = batch["inputs"]
    if not isinstance(inputs, torch.Tensor) or inputs.ndim != 2 or len(inputs) == 0:
        raise ProtocolError("nonempty [batch, sequence] inputs required; no padded rows")
    n = len(inputs)
    if any(not isinstance(v, torch.Tensor) or v.ndim == 0 or len(v) != n or v.device != inputs.device
           for v in batch.values()):
        raise ProtocolError("inconsistent tensor batch rows/devices")
    ids = batch["puzzle_identifiers"]
    if ids.shape != (n,) or ids.dtype not in (torch.int32, torch.int64) or bool((ids < 0).any()):
        raise ProtocolError("invalid puzzle IDs / padding IDs")
    if "labels" in batch:
        labels = batch["labels"]
        if labels.shape != inputs.shape or labels.dtype not in (torch.int32, torch.int64):
            raise ProtocolError("Sudoku requires one integer label sequence per example (M=1)")
        if not bool((labels != -100).any(-1).all()):
            raise ProtocolError("remove all-ignored padded rows before reasoning")
    return n


def exact_correct(logits, labels):
    mask = labels != -100
    return ((logits.argmax(-1) == labels) | ~mask).all(-1) & mask.any(-1)


class DynamicSparseEmbedding(nn.Module):
    """Upstream sparse embedding semantics, with variable active-row count."""

    def __init__(self, weights, cast_to):
        super().__init__()
        self.register_buffer("weights", weights.detach().clone())
        self.cast_to = cast_to
        self.local_weights = None
        self.local_ids = None

    def forward(self, ids):
        if ids.ndim != 1 or ids.dtype not in (torch.int32, torch.int64):
            raise ProtocolError("sparse IDs must be a one-dimensional integer tensor")
        if bool(((ids < 0) | (ids >= len(self.weights))).any()):
            raise ProtocolError("sparse puzzle ID out of range")
        value = self.weights[ids.long()]
        if self.training and torch.is_grad_enabled():
            if self.local_weights is not None:
                raise ProtocolError("multiple differentiable sparse lookups before optimizer zero_grad")
            self.local_weights = value.detach().requires_grad_(True)
            self.local_ids = ids.detach().long().clone()
            value = self.local_weights
        return value.to(self.cast_to)

    def clear(self):
        self.local_weights = self.local_ids = None


def load_trm_inner(root: Path, config: Config, metadata: dict):
    """Read-only use of upstream model classes; never import pretrain.py aliases."""
    root = Path(root).resolve()
    required = ("models/common.py", "models/layers.py", "models/sparse_embedding.py",
                "models/recursive_reasoning/trm.py")
    sources = {name: sha256_file(root / name) for name in required}
    for name, module in list(sys.modules.items()):
        if name == "models" or name.startswith("models."):
            file = getattr(module, "__file__", None)
            if file and not Path(file).resolve().is_relative_to(root):
                raise ProtocolError(f"foreign upstream module already imported: {name}: {file}")
    sys.path.insert(0, str(root))
    try:
        upstream = importlib.import_module("models.recursive_reasoning.trm")
    except ImportError as exc:
        raise ProtocolError(f"TRM dependencies unavailable (no model fallback): {exc}") from exc
    finally:
        sys.path.pop(0)
    inner_config = upstream.TinyRecursiveReasoningModel_ACTV1Config(
        batch_size=config.batch_size, seq_len=metadata["seq_len"], vocab_size=metadata["vocab_size"],
        num_puzzle_identifiers=metadata["num_puzzle_identifiers"],
        puzzle_emb_ndim=config.puzzle_emb_ndim, puzzle_emb_len=config.puzzle_emb_len,
        H_cycles=config.h_cycles, L_cycles=config.l_cycles, H_layers=0, L_layers=config.l_layers,
        hidden_size=config.hidden_size, num_heads=config.num_heads, expansion=4,
        pos_encodings="rope", forward_dtype=config.forward_dtype, rms_norm_eps=config.norm_eps,
        halt_max_steps=config.train_max_steps, halt_exploration_prob=0.0,
        mlp_t=False, no_ACT_continue=True,
    )
    return upstream.TinyRecursiveReasoningModel_ACTV1_Inner(inner_config), sources


@dataclass
class TrainingStep:
    loss: torch.Tensor
    task_loss: torch.Tensor
    q_loss: torch.Tensor
    exploration_carry: Carry
    winner: torch.Tensor
    winning_q: torch.Tensor
    correctness: torch.Tensor
    replay_max_abs_error: float


class CandidatePool(nn.Module):
    """Native per-reasoning-forward input encoding; no episode embedding cache.

    Exploration and winner replay each encode the inputs under the SAME
    parameter values, since the optimizer runs only after both passes. The next
    supervision step encodes again using the updated dense/sparse parameters.
    """

    def __init__(self, inner, config: Config):
        super().__init__()
        self.inner, self.config = inner, config.validate()
        inner.puzzle_emb = DynamicSparseEmbedding(inner.puzzle_emb.weights, inner.forward_dtype)
        # Initialization remains an explicit assumption, not an author release.
        device = next(inner.parameters()).device
        self.noise_W_H = nn.Parameter(torch.eye(config.hidden_size, device=device) * config.noise_init)
        self.noise_W_L = nn.Parameter(torch.eye(config.hidden_size, device=device) * config.noise_init)

    def protocol_gate(self):
        """Runner compatibility metadata; no frozen-input or episode-cache policy."""
        return {
            "status": "native_per_forward",
            "embedding_semantics": "current_parameters_per_reasoning_forward",
            "forward_cache_scope": "one_reasoning_forward",
            "input_embedding_gradients": "native_autograd",
            "sparse_puzzle_embedding_update": "native_signsgd",
            "optimizer_update_between_exploration_and_replay": False,
            "checkpoint_boundary": "episode_boundary_only",
            "strict_reproduction": False,
        }

    def initial_carry(self, rows: int, device):
        if type(rows) is not int or rows < 1:
            raise ProtocolError("positive integer initial carry rows required")
        length = self.inner.config.seq_len + self.inner.puzzle_emb_len
        shape = (rows, length, self.config.hidden_size)
        dtype = self.inner.forward_dtype
        return Carry(torch.randn(shape, dtype=dtype, device=device), torch.randn(shape, dtype=dtype, device=device))

    def sample_noise(self, carry):
        return [(torch.randn_like(carry.z_H), torch.randn_like(carry.z_L)) for _ in range(self.config.h_cycles)]

    def _perturb(self, state, noise, matrix):
        value = state + noise * (state @ matrix.to(state.dtype))
        value32 = value.float()
        return (value32 * torch.rsqrt(value32.square().mean(-1, keepdim=True) + self.config.norm_eps)).to(value.dtype)

    def reasoning_step(self, carry, batch, noise):
        if len(noise) != self.config.h_cycles:
            raise ProtocolError("one independent noise pair is required per internal cycle")
        embedding = self.inner._input_embeddings(batch["inputs"], batch["puzzle_identifiers"])
        seq_info = {"cos_sin": self.inner.rotary_emb() if hasattr(self.inner, "rotary_emb") else None}
        zh, zl = carry.z_H.detach(), carry.z_L.detach()
        for cycle, (eh, el) in enumerate(noise):
            with torch.no_grad() if cycle < self.config.h_cycles - 1 else nullcontext():
                zh = self._perturb(zh, eh, self.noise_W_H)
                zl = self._perturb(zl, el, self.noise_W_L)
                for _ in range(self.config.l_cycles):
                    zl = self.inner.L_level(zl, zh + embedding, **seq_info)
                zh = self.inner.L_level(zh, zl, **seq_info)
        logits = self.inner.lm_head(zh)[:, self.inner.puzzle_emb_len:]
        q = self.inner.q_head(zh[:, 0].detach()).float()[..., 0]
        return Carry(zh.detach(), zl.detach()), logits, q

    def training_step(self, batch, carry, candidates: int):
        if not self.training or not torch.is_grad_enabled():
            raise ProtocolError("training_step requires train mode and enabled autograd")
        if type(candidates) is not int or candidates < 1:
            raise ProtocolError("positive integer candidate count required")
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
            losses = token_loss(logits, expanded["labels"]).view(n, candidates)
            winner = losses.argmin(-1)
            correct = exact_correct(logits, expanded["labels"]).view(n, candidates)
        # Q supervision sees detached ALL-candidate exploration states only.
        q = self.inner.q_head(exploration.z_H[:, 0].detach()).float()[..., 0].view(n, candidates)
        q_loss = F.binary_cross_entropy_with_logits(q, correct.float())
        rows = torch.arange(n, device=winner.device) * candidates + winner
        replay_noise = [(eh[rows], el[rows]) for eh, el in noise]
        # No optimizer update occurs between exploration and this replay.
        # Native input encoding creates the compact differentiable sparse leaf.
        _, replay, _ = self.reasoning_step(carry.select(rows), batch, replay_noise)
        task_loss = token_loss(replay, batch["labels"]).mean()
        error = float((replay.detach().float() - logits[rows].float()).abs().max())
        if not bool(torch.isfinite(logits).all()) or not bool(torch.isfinite(q).all()):
            raise FloatingPointError("non-finite exploration / halting scores")
        return TrainingStep(task_loss + q_loss, task_loss, q_loss, exploration, winner,
                            q.detach().gather(1, winner[:, None]).squeeze(1), correct, error)

    @torch.no_grad()
    def infer(self, batch, candidates: int, steps: int = 16):
        if type(steps) is not int or steps != 16:
            raise ProtocolError("evaluation must run exactly 16 recurrent steps")
        if type(candidates) is not int or candidates < 1:
            raise ProtocolError("positive candidate count required")
        n = validate_batch(batch, labels_required=False)
        expanded = {k: v.repeat_interleave(candidates, dim=0) for k, v in batch.items()}
        carry = self.initial_carry(n * candidates, batch["inputs"].device)
        for _ in range(steps):
            carry, logits, q = self.reasoning_step(carry, expanded, self.sample_noise(carry))
        if not bool(torch.isfinite(logits).all()) or not bool(torch.isfinite(q).all()):
            raise FloatingPointError("non-finite final inference logits/Q")
        return logits.reshape(n, candidates, *logits.shape[1:]), q.reshape(n, candidates)

    @torch.no_grad()
    def inference(self, batch, candidates: int, steps: int = 16):
        """Target-free final-Q selection; infer() exposes all candidates."""
        logits, q = self.infer(batch, candidates, steps)
        winner = q.argmax(-1)
        rows = torch.arange(len(winner), device=winner.device)
        return {"predictions": logits[rows, winner].argmax(-1), "winner": winner,
                "logits": logits, "q": q, "steps": steps}
