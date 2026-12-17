"""Run specifications. Every knob of every pilot is fixed here, before any result exists (pre-registration by file hash:
`spec_digest` is stored in each checkpoint and in each receipt).

Sudoku
  frozen    cRRM-8, B=132, 65104 updates (the user's frozen runs; read-only)
  ft_*      continue a frozen cRRM-8 checkpoint (raw weights + optimizer + EMA) for 8192 more updates with one change
  r_*       train from scratch with the frozen recipe plus one change
Game24 (new protocol game24-fixed-v1)
  g*_*      K_train in {1, 8, 16}; batching compact/refill; PAD supervised, one shared puzzle id, 10% validation split
  trm_g24   TRM with the same data protocol
"""
from __future__ import annotations

from dataclasses import asdict, dataclass, replace

from .common import digest

WINNER_RULES = ("min", "random", "mean")


@dataclass(frozen=True)
class Spec:
    name: str
    task: str                         # "sudoku" | "game24"
    model: str = "crrm"               # "crrm" | "trm" (official TRM + ACT wrapper, Game24 baseline)
    train_candidates: int = 8
    batch_size: int = 132
    batching: str = "compact"         # "compact" (frozen cRRM episodes) | "refill" (TRM slots)
    halt_explore: float = 0.0         # TRM uses 0.1, the frozen cRRM run 0
    continue_after_solve: float = 0.0  # E2 / D1: refill slot with winner q > 0 keeps running with this probability (0 = off)
    constant_b_norm: bool = False     # E6: compact batching only; per-step loss x n_t / B (the constant-B normalisation refill has by construction)
    winner_rule: str = "min"          # O1 / M1a-M1b: which chains get the task-loss gradient: "min" (WTA, frozen) | "random" | "mean"
    replay_checkpoint: bool = False   # V6-5: activation-checkpoint the grad-enabled L_level calls of the replay (same update, less memory)
    mlp_t: bool = False               # O2 / M5: token-mixing MLP backbone with no positional encodings (official Sudoku-MLP recipe)
    anchor_weight: float = 0.0
    noise_weight_decay: float | None = None
    parent: str | None = None         # frozen run id to fine-tune from, e.g. "k8_s0"
    updates: int = 65104              # fine-tune: additional updates; scratch: total updates
    val_every: int = 8138             # in updates
    patience: int | None = None       # early stopping (new setting; Game24 only)
    h_cycles: int = 3
    l_cycles: int = 6
    note: str = ""

    def __post_init__(self):
        if self.winner_rule not in WINNER_RULES:
            raise ValueError(f"winner_rule must be one of {WINNER_RULES}, got {self.winner_rule!r}")
        # O2: the token-mixing backbone is defined for the Sudoku sequence length only (the SwiGLU width is seq_len +
        # puzzle_emb_len); with another task it would have no meaning. It is also only reachable through the cRRM pool:
        # train.build dispatches on `task` alone and never reads `model`, so model='trm' with mlp_t=True would build a
        # cRRM-MLP that is registered under another name. The parent combination (fine-tuning a frozen attention
        # checkpoint into an MLP one) is refused in train.build_sudoku with a ProtocolError, because it depends on the
        # parent run rather than on the spec.
        if type(self.mlp_t) is not bool:
            raise ValueError(f"mlp_t must be a bool, got {self.mlp_t!r}")
        if self.mlp_t and self.task != "sudoku":
            raise ValueError(f"mlp_t is defined for task='sudoku' only, got task={self.task!r}")
        if self.mlp_t and self.model != "crrm":
            raise ValueError(f"mlp_t is defined for model='crrm' only, got task={self.task!r} model={self.model!r}")
        # V6-5: the flag patches the official TRM `L_level` of the cRRM pool. train.build dispatch on `task` alone, so a
        # maze / arc / trm_g24 spec carrying the flag would be registered and digested as checkpointed and then train
        # unpatched (the same trap as winner_rule below). A non-bool is refused like `mlp_t`.
        if type(self.replay_checkpoint) is not bool:
            raise ValueError(f"replay_checkpoint must be a bool, got {self.replay_checkpoint!r}")
        if self.replay_checkpoint and (self.task not in ("sudoku", "game24") or self.model != "crrm"):
            raise ValueError(f"replay_checkpoint is only defined for task in ('sudoku', 'game24') and model='crrm', "
                             f"got task={self.task!r} model={self.model!r}")
        # O1: the rules other than WTA are only defined for the cRRM pool on Sudoku / Game24 with at least two
        # candidates and no anchor. Refuse the undefined combinations here, so a spec cannot be registered, digested and
        # then fail only in the first training_step (maze_lab / arc_lab / trm_g24 never pass winner_rule, so such a spec
        # would otherwise be digested and logged as "random"/"mean" while training with "min").
        if self.winner_rule == "min":
            return
        if self.anchor_weight > 0:
            raise ValueError(f"winner_rule={self.winner_rule!r} cannot be combined with anchor_weight > 0")
        if self.train_candidates < 2:
            raise ValueError(f"winner_rule={self.winner_rule!r} needs train_candidates >= 2, got {self.train_candidates}")
        if self.task not in ("sudoku", "game24") or self.model != "crrm":
            raise ValueError(f"winner_rule={self.winner_rule!r} is only defined for task in ('sudoku', 'game24') and "
                             f"model='crrm', got task={self.task!r} model={self.model!r}")

    def digest(self) -> str:
        d = asdict(self)
        if d.get("continue_after_solve") == 0.0:
            d.pop("continue_after_solve")  # the digest of every spec that predates E2 stays unchanged
        if d.get("constant_b_norm") is False:
            d.pop("constant_b_norm")  # same for E6
        if d.get("winner_rule") == "min":
            d.pop("winner_rule")  # same for O1: every pre-v6 spec keeps its recorded digest
        if d.get("mlp_t") is False:
            d.pop("mlp_t")  # same for O2
        if d.get("replay_checkpoint") is False:
            d.pop("replay_checkpoint")  # same for V6-5: every spec that predates it keeps its recorded digest
        return digest(d)

    def with_(self, **kw) -> "Spec":
        return replace(self, **kw)


FT = dict(task="sudoku", train_candidates=8, batch_size=132, parent="k8_s0", updates=8192, val_every=2048)
SCRATCH = dict(task="sudoku", train_candidates=8, batch_size=132, updates=65104, val_every=8138)

SUDOKU = {s.name: s for s in (
    Spec("ft_b0", **FT, note="control: the frozen objective and batching, 8192 more updates"),
    Spec("ft_b0_cb", **FT, constant_b_norm=True,
         note="E6: ft_b0 with the per-step loss multiplied by n_t / B (constant-B normalisation, pre-registered 2026-10-22)"),
    Spec("ft_b0_x4", **{**FT, "updates": 32768, "val_every": 4096},
         note="exposure-matched control: ft_b0 for 4 x 8192 updates (about 270k fresh examples), pre-registered 2026-10-22"),
    Spec("ft_rf", **FT, batching="refill", halt_explore=0.1, note="TRM slot refill + 10% halt exploration"),
    Spec("ft_anchor", **FT, anchor_weight=1.0, note="candidate-0 trajectory trained every step (lambda = 1)"),
    Spec("ft_rf_anchor", **FT, batching="refill", halt_explore=0.1, anchor_weight=1.0),
    Spec("ft_rf_e0", **FT, batching="refill", halt_explore=0.0,
         note="E1: slot refill WITHOUT halt exploration (epsilon 0)"),
    Spec("ft_rf_e0_rand", **FT, batching="refill", halt_explore=0.0, winner_rule="random",
         note="M1a: ft_rf_e0 with a uniformly random replayed chain (same compute)"),
    Spec("ft_rf_e0_mean", **FT, batching="refill", halt_explore=0.0, winner_rule="mean",
         note="M1a: ft_rf_e0 with the mean task loss over all K replayed chains (about K times the replay compute)"),
    Spec("ft_rf_e0_mean_ck", **FT, batching="refill", halt_explore=0.0, winner_rule="mean", replay_checkpoint=True,
         note="V6-5: ft_rf_e0_mean with activation checkpointing of the replay, the 24 GB feasible version of the mean arm "
              "(update-neutral: same loss and parameters, only the stored activations shrink; the uncheckpointed mean spec "
              "is kept for the record and is known to run out of memory at B=132)"),
    Spec("r_rf", **SCRATCH, batching="refill", halt_explore=0.1, note="from scratch, refill only"),
    Spec("r_w", **SCRATCH, noise_weight_decay=0.0, note="from scratch, W_H/W_L without weight decay"),
    Spec("r_rf_anchor", **SCRATCH, batching="refill", halt_explore=0.1, anchor_weight=1.0),
    Spec("r_anchor", **SCRATCH, anchor_weight=1.0, note="from scratch, anchored trajectory only (used when refill is moot, see G_A0)"),
    Spec("r_rf_cont", **SCRATCH, batching="refill", halt_explore=0.1, continue_after_solve=0.5,
         note="E2 / D1: r_rf plus continue after solving with probability 0.5 (pre-registered)"),
    Spec("r_rf_rand", **SCRATCH, batching="refill", halt_explore=0.1, winner_rule="random",
         note="M1b: r_rf with a uniformly random replayed chain (same compute)"),
    Spec("r_rf_mean", **SCRATCH, batching="refill", halt_explore=0.1, winner_rule="mean",
         note="M1b: r_rf with the mean task loss over all K replayed chains (about K times the replay compute)"),
    Spec("r_rf_mean_ck", **SCRATCH, batching="refill", halt_explore=0.1, winner_rule="mean", replay_checkpoint=True,
         note="V6-5: r_rf_mean with activation checkpointing of the replay, the 24 GB feasible version of the mean arm "
              "(update-neutral: same loss and parameters, only the stored activations shrink; the uncheckpointed mean spec "
              "is kept for the record and is known to run out of memory at B=132)"),
    Spec("r_rf_mlp", **SCRATCH, batching="refill", halt_explore=0.1, mlp_t=True,
         note="M5: CoRe-8-MLP: r_rf with the token-mixing MLP backbone (mlp_t=True, pos_encodings none)"),
)}

G24 = dict(task="game24", l_cycles=4, updates=65104, val_every=2000, patience=15)
GAME24 = {s.name: s for s in (
    Spec("g16_compact", **G24, train_candidates=16, batch_size=72, batching="compact"),
    Spec("g16_refill", **G24, train_candidates=16, batch_size=72, batching="refill", halt_explore=0.1),
    Spec("g8_compact", **G24, train_candidates=8, batch_size=132, batching="compact"),
    Spec("g8_refill", **G24, train_candidates=8, batch_size=132, batching="refill", halt_explore=0.1),
    Spec("g1_compact", **G24, train_candidates=1, batch_size=480, batching="compact"),
    Spec("g1_refill", **G24, train_candidates=1, batch_size=480, batching="refill", halt_explore=0.1),
    Spec("trm_g24", **G24, model="trm", train_candidates=1, batch_size=768, batching="refill", halt_explore=0.1,
         note="official TRM + ACT (carry persistence, slot refill, 10% halt exploration) with the multi-solution loss"),
)}
ALL = {**SUDOKU, **GAME24}

# ------------------------------------------------------------------------------------------ pre-registered gates
GATES = {
    # A0 stopping profile (frozen k8 RAW weights, training batches, frozen episode rule, no parameter update). Refill differs from the
    # frozen compact episodes only through rows that halt EARLY (winner q > 0 before step 16) or the 10% halt exploration.
    # If fewer than `min_early_halt_share` of the rows halt before step 16 (mean over the five k8 seeds), ft_rf / r_rf / ft_rf_anchor /
    # r_rf_anchor are equivalent to their compact counterparts in expectation and are SKIPPED (recorded, not run).
    "G_A0": {"min_early_halt_share": 0.05, "skipped_if_below": ["ft_rf", "ft_rf_anchor", "r_rf", "r_rf_anchor"]},
    # fine-tune pilots (A1): validation first@1 (K=1, T=16, tau=1) after the last update, per parent seed
    "G_A1": {"min_gain_pp_over_ft_b0": 3.0, "max_q8_drop_pp": 1.0, "parents": ["k8_s0", "k8_s1"]},
    # from-scratch refill pilot (A2) against the frozen k8_s0 on the same validation set
    "G_A2": {"expand_all_seeds_pp": 8.0, "expand_one_more_seed_pp": 3.0},
    # Game24: validation strict Q@1 selects the batching design for K_train = 16
    "G_B1": {"metric": "strict_q_at_1_validation"},
    # Game24 success (test, strict decoder): either condition marks the protocol repair as effective
    "G_B3": {"strict_q1_min": 0.05, "verifier_at_32_min": 0.20},
}
