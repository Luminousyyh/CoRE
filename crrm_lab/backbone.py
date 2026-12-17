"""O2 / M5: the inner-network builder with the optional token-mixing MLP backbone.

`load_trm_inner` (repairs/xrrm_paper_protocol_v2/model.py) hard-codes `mlp_t=False` and `pos_encodings="rope"` and is part
of `source_hashes()`, so the option cannot be added there. With `mlp_t=False` this module is a pure delegation: one call,
no extra tensor, no extra RNG draw, so every pre-v6 run keeps its initial weights bit for bit. With `mlp_t=True` it reuses
`load_trm_inner` for the upstream source hashes / foreign-module check / `sys.path` handling, then rebuilds the same inner
class from a pydantic copy of its config with `mlp_t=True` and no positional encodings (the official TRM Sudoku-MLP
recipe). The attention model built on the way is discarded; it costs its own initialization RNG, which is acceptable for
the new specs only (see the V6-2a report).
"""
from __future__ import annotations

from .common import REPO  # noqa: F401  (importing common puts the repo and scripts/ on sys.path)
from repairs.xrrm_paper_protocol_v2.model import load_trm_inner


def load_inner(root, config, metadata, *, mlp_t: bool = False):
    """Return `(inner, sources)`; `sources` are the upstream file hashes of `load_trm_inner` in both branches."""
    if not mlp_t:
        return load_trm_inner(root, config, metadata)
    inner, sources = load_trm_inner(root, config, metadata)
    mlp_config = inner.config.model_copy(update={"mlp_t": True, "pos_encodings": "none"})
    return type(inner)(mlp_config), sources
