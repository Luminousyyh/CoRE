"""V6-2b: activation checkpointing for the official TRM recursion, installed per instance (third_party untouched).

`TinyRecursiveReasoningModel_ACTV1_Inner.forward` (third_party TinyRecursiveModels, commit c0110373) runs the first
`H_cycles - 1` loops under `torch.no_grad()` and keeps a graph only for the last loop: `L_cycles` calls of
`self.L_level(z_L, z_H + input_embeddings)` plus one `self.L_level(z_H, z_L)`. Those `L_cycles + 1` calls are the whole
activation cost of the backward pass, so wrapping exactly them in
`torch.utils.checkpoint.checkpoint(..., use_reentrant=False)` lowers the stored activations without touching the forward
arithmetic, the optimizer or the loss. The `no_grad` loops keep the original, unwrapped call.

Premise: the official TRM inner model has no dropout and no other RNG-drawing submodule, so a recomputation reproduces
the forward pass bit for bit and the checkpointed update is the same update. `enable_checkpointing` therefore refuses to
install when the `L_level` submodule tree contains a stochastic module (`ValueError`): a redrawn activation would make
the recomputed gradient silently differ from the gradient of the forward pass.

Measurement / memory tool only. This module defines no training semantics, is NOT in `common.source_hashes()`, never
opens `third_party/`, and replaces `L_level.forward` on the *instance* (never on the class), so `restore()` returns the
object to exactly the state it was in.
"""
from __future__ import annotations

import torch
from torch.utils.checkpoint import checkpoint

# Module types that draw randomness on every forward. The static scan below also matches by class name so that a custom
# stochastic module (not a torch.nn dropout) is rejected as well.
_STOCHASTIC_TYPES = tuple(
    getattr(torch.nn, name) for name in
    ("Dropout", "Dropout1d", "Dropout2d", "Dropout3d", "AlphaDropout", "FeatureAlphaDropout")
    if hasattr(torch.nn, name)
)
_STOCHASTIC_NAME_PARTS = ("dropout", "noise", "stochastic", "random")


def _stochastic_submodules(module) -> list:
    """Names of the submodules of `module` whose forward draws randomness (a static, name/type based scan)."""
    found = []
    for name, sub in module.named_modules():
        class_name = type(sub).__name__
        if isinstance(sub, _STOCHASTIC_TYPES) or any(part in class_name.lower() for part in _STOCHASTIC_NAME_PARTS):
            found.append("%s[%s]" % (name or "<L_level>", class_name))
    return found


def _find_level(model):
    """`L_level` of the official TRM inner module, found from the inner module or from any wrapper around it."""
    for module in model.modules():
        level = getattr(module, "L_level", None)
        if isinstance(level, torch.nn.Module):
            return level
    raise ValueError("no L_level found: pass the official TRM inner module or a wrapper (e.g. the ACT loss head) "
                     "that contains it")


class _CheckpointHandle:
    """Handle returned by `enable_checkpointing`: the counters plus the `restore()` that removes the instance patch."""

    def __init__(self, level, original):
        self.level = level
        self._original = original          # the original bound method
        self._patcher = self._forward      # bound once: a fresh `self._forward` on every access is a new object
        self.calls = 0                     # forward passes that went through torch.utils.checkpoint (grad only)
        self._runs = 0                     # executions of the wrapped body: one per forward, one more per recompute

    @property
    def recomputes(self) -> int:
        """Number of backward-pass recomputations (the wrapped body runs once more per checkpointed forward)."""
        return self._runs - self.calls

    def install(self):
        self.level.forward = self._patcher

    def restore(self):
        """Drop the instance attribute; `L_level.forward` is the untouched class function again."""
        if self.level.__dict__.get("forward") is self._patcher:
            del self.level.__dict__["forward"]

    def _body(self, hidden_states, input_injection, **kwargs):
        self._runs += 1
        return self._original(hidden_states, input_injection, **kwargs)

    def _forward(self, hidden_states, input_injection, **kwargs):
        if not torch.is_grad_enabled():  # the no_grad part of the recursion keeps the original call
            return self._original(hidden_states, input_injection, **kwargs)
        self.calls += 1
        return checkpoint(self._body, hidden_states, input_injection, use_reentrant=False, **kwargs)


def enable_checkpointing(model):
    """Wrap every grad-enabled `L_level` call of an already built official TRM model in activation checkpointing.

    `model` may be the `ACTLossHead` wrapper or the `TinyRecursiveReasoningModel_ACTV1_Inner` itself. Returns a handle
    with `calls`, `recomputes` and `restore()`; raises `RuntimeError` if the level is already patched and `ValueError`
    if a stochastic submodule is present (see the module docstring).
    """
    level = _find_level(model)
    if "forward" in level.__dict__:
        raise RuntimeError("L_level.forward is already an instance attribute (already checkpointed or overridden): "
                           "call restore() on the existing handle first")
    stochastic = _stochastic_submodules(level)
    if stochastic:
        raise ValueError("refusing to checkpoint L_level: stochastic submodule(s) would be redrawn on every "
                         "recomputation, so the gradient would no longer be the gradient of the forward pass: "
                         + ", ".join(stochastic))
    handle = _CheckpointHandle(level, level.forward)
    handle.install()
    return handle
