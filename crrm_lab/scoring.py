"""Per-row task loss and exact-correctness for the two tasks. Pure tensor functions, no model state.

A scorer maps (logits [N,L,V], rows: dict of per-row tensors) -> (loss [N], correct [N] bool).
`sudoku_score` is the frozen definition (float64 stablemax, valid-token mean, one label sequence per example).
`game24_score` is the multi-solution definition of the paper's Algorithm 2: minimum loss over all valid targets.
"""
from __future__ import annotations

import torch

from .common import REPO  # noqa: F401  (puts the repo and scripts/ on sys.path)
from repairs.xrrm_paper_protocol_v2.model import exact_correct, token_loss


def sudoku_score(logits, rows):
    labels = rows["labels"]
    return token_loss(logits, labels), exact_correct(logits, labels)


def multi_solution_loss(logits, targets, target_mask):
    """Min over valid solutions of the mean stablemax CE over supervised positions.

    `correct` = some valid solution matches the argmax prediction on every supervised position.
    logits [N,L,V]; targets [N,S,L] (-100 = unsupervised); target_mask [N,S] (False = absent solution slot).
    """
    if not bool(target_mask.any(-1).all()):
        raise ValueError("a row has no valid solution")
    sup = (targets != -100) & target_mask[..., None]
    x = logits.to(torch.float64)
    log_scale = torch.where(x < 0, -torch.log1p((-x).clamp_min(0)), torch.log1p(x.clamp_min(0)))
    logp = log_scale - torch.logsumexp(log_scale, dim=-1, keepdim=True)
    gathered = logp.unsqueeze(1).expand(-1, targets.shape[1], -1, -1).gather(-1, targets.clamp_min(0).unsqueeze(-1)).squeeze(-1)
    ce = -(gathered * sup).sum(-1) / sup.sum(-1).clamp_min(1)
    ce = ce.masked_fill(~target_mask, float("inf"))
    pred = logits.argmax(-1)
    ok = ((pred.unsqueeze(1) == targets) | ~sup).all(-1) & sup.any(-1)
    return ce.min(-1).values, ok.any(-1)


def game24_score(logits, rows):
    return multi_solution_loss(logits, rows["valid_targets"], rows["target_mask"])
