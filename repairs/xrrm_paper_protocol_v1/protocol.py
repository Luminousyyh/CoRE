"""Explicit protocol contract and fail-closed reproducibility assessment."""
from __future__ import annotations

from dataclasses import asdict, dataclass
import hashlib
import json
import math
from pathlib import Path

from . import PROTOCOL_ID


class ProtocolError(ValueError):
    pass


PAPER_BATCH_SIZES = {1: 480, 2: 349, 4: 226, 8: 132, 16: 72, 32: 38}
FROZEN_PILOT_SHA256 = "7e2d9a5fe0156ee15b62ca0591c7bbdab02e62ce59b526c733fa101743888de4"
UPSTREAM_COMMIT = "c01103738605ba39d1430519b1ee0c62f4c707f8"

# These are scientific/equivalence blockers, NOT permissions to silently choose
# defaults and then declare the result a paper reproduction.
STRICT_BLOCKERS = (
    "Paper Algorithm 2 leaves training T symbolic. T=16 is inherited from TRM, not confirmed by the xRRM authors.",
    "The initialization of learned W_H/W_L is not specified in the supplied paper; 0.1*I is an explicit assumption.",
    "Per-example active-batch compaction and active-mean loss need equivalence confirmation against the authors' batched trainer.",
    "Paper-scale training, exact update/FLOP budget and five-seed dataset provenance have not been independently validated.",
    "Real AdamATan2 CUDA training/resume and BF16 replay parity have not been validated by this local CPU repair.",
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def digest(value) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()).hexdigest()


@dataclass(frozen=True)
class Config:
    seed: int = 0
    train_candidates: int = 8
    batch_size: int = 132
    train_max_steps: int = 16
    eval_steps: int = 16
    eval_candidates: tuple[int, ...] = (1, 2, 4, 8, 16, 32)
    # Upstream: floor(50000 epochs * 1000 groups / 768). Not batches*8.
    total_updates: int = 65104
    epochs_per_iter: int = 5000
    lr: float = 1e-4
    puzzle_emb_lr: float = 1e-4
    weight_decay: float = 1.0
    puzzle_emb_weight_decay: float = 1.0
    betas: tuple[float, float] = (0.9, 0.95)
    warmup_updates: int = 2000
    lr_min_ratio: float = 1.0
    ema_rate: float = 0.999
    hidden_size: int = 512
    num_heads: int = 8
    h_cycles: int = 3
    l_cycles: int = 6
    l_layers: int = 2
    puzzle_emb_ndim: int = 512
    puzzle_emb_len: int = 16
    noise_init: float = 0.1
    norm_eps: float = 1e-5
    forward_dtype: str = "bfloat16"
    # No implicit optimizer fallback; only the smoke subcommand sets this.
    diagnostic_adamw: bool = False

    def validate(self):
        for name in ("train_candidates", "batch_size", "train_max_steps", "total_updates", "epochs_per_iter",
                     "hidden_size", "num_heads", "h_cycles", "l_cycles", "l_layers"):
            if type(getattr(self, name)) is not int or getattr(self, name) < 1:
                raise ProtocolError(f"{name} must be a positive integer")
        if type(self.seed) is not int or self.seed < 0:
            raise ProtocolError("seed must be a nonnegative integer")
        if type(self.eval_steps) is not int or self.eval_steps != 16:
            raise ProtocolError("Table 6 / Algorithm 3 require exactly 16 inference steps")
        if not self.eval_candidates or len(set(self.eval_candidates)) != len(self.eval_candidates):
            raise ProtocolError("eval candidates must be nonempty and unique")
        if any(type(k) is not int or k < 1 for k in self.eval_candidates):
            raise ProtocolError("invalid evaluation candidate count")
        if self.hidden_size % self.num_heads or (self.hidden_size // self.num_heads) % 2:
            raise ProtocolError("RoPE requires an even integral head dimension")
        if self.puzzle_emb_ndim < 1 or self.puzzle_emb_len * self.hidden_size < self.puzzle_emb_ndim:
            raise ProtocolError("this profile requires a nonempty, sufficiently long puzzle embedding")
        if type(self.warmup_updates) is not int or self.warmup_updates < 0:
            raise ProtocolError("warmup_updates must be nonnegative")
        for name in ("lr", "puzzle_emb_lr", "weight_decay", "puzzle_emb_weight_decay", "noise_init", "norm_eps"):
            value = getattr(self, name)
            if not math.isfinite(value) or value < 0:
                raise ProtocolError(f"invalid {name}")
        if self.norm_eps == 0 or self.lr <= 0 or self.puzzle_emb_lr <= 0:
            raise ProtocolError("learning rates and norm epsilon must be positive")
        if len(self.betas) != 2 or any(not 0 <= b < 1 for b in self.betas):
            raise ProtocolError("invalid betas")
        if not 0 <= self.ema_rate < 1 or not 0 <= self.lr_min_ratio <= 1:
            raise ProtocolError("invalid EMA or LR minimum ratio")
        if self.forward_dtype not in ("float32", "bfloat16"):
            raise ProtocolError("unsupported forward dtype")
        return self

    def as_dict(self):
        # JSON normalization also prevents tuple/list mismatches on resume.
        return json.loads(json.dumps(asdict(self)))

    @classmethod
    def from_dict(cls, value):
        value = dict(value)
        for name in ("eval_candidates", "betas"):
            if name in value:
                value[name] = tuple(value[name])
        return cls(**value).validate()


def assessment(config: Config | None = None) -> dict:
    blockers = list(STRICT_BLOCKERS)
    if config is not None:
        config.validate()
        if config.diagnostic_adamw:
            blockers.append("Diagnostic AdamW is explicitly NOT the TRM optimizer.")
        if config.batch_size != PAPER_BATCH_SIZES.get(config.train_candidates):
            blockers.append("Training batch size differs from paper Table 5.")
    return {
        "protocol_id": PROTOCOL_ID,
        "status": "implementation_candidate_not_strict_reproduction",
        "strict_reproduction": False,
        "strict_ready": False,
        "blockers": blockers,
        "kernel_contracts_pending_test_validation": [
            "Algorithm 1 independent Gaussian per-cycle perturbations, last-cycle gradient only",
            "Algorithm 2 hard WTA same-noise replay, detached all-candidate Q, winner q>0 per example",
            "Algorithm 3 final-Q selection after exactly 16 steps (no inference early halt)",
            "final-candidate any-correct coverage and exact expected source-ID set, excluding padding",
            "fail-closed gate: no production launcher, no legacy checkpoint promotion",
        ],
    }

