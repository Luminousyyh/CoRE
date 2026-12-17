"""Post-hoc readout rules on a K-chain rollout (E2 secondary readout, pre-registered 2026-10-22).

This module is NOT in common.source_hashes(), so a fix here never invalidates the resume hash of a running or finished run.

  ok[t, N, K]  bool   exact correctness of every chain after step t (0-indexed)
  q[t, N, K]   float  correctness logit after step t

Rules (the same definitions as papers/core_icml_20261016/scripts/commit_readout.py, which chose the rule post hoc on VALIDATION data):
  fixed  read every chain at the last step T
  q>0    read a chain at the first step with q > 0
  x2     read a chain at the first step t with q_t > 0 and q_{t-1} > 0 (commit-x2); a chain that never commits is read at step T

v6 (M3): `fixed_at_table` returns fixed@t for t = 1..T plus the two adaptive rules at T and the per-puzzle q_select
correctness; `pack_per_puzzle_ok` / `unpack_per_puzzle_ok` serialise that table for the JSON record.
"""
from __future__ import annotations

import zlib

import numpy as np


def _arr(x, dtype):
    if hasattr(x, "detach"):
        x = x.detach().cpu().numpy()
    return np.asarray(x, dtype=dtype)


def rules(q):
    """{name: cond[T, N, K] bool}: cond[t] is True where the rule commits at step t."""
    h = q > 0
    x2 = np.zeros_like(h)
    x2[1:] = h[1:] & h[:-1]
    return {"fixed": np.zeros_like(h), "q>0": h, "x2": x2}


def commit_step(cond, T):
    """[N, K] index of the first step at which `cond` holds, T-1 when it never does."""
    return np.where(cond[:T].any(0), cond[:T].argmax(0), T - 1)


def read_at_commit(ok, q, cond, T):
    first = commit_step(cond, T)
    okc = np.take_along_axis(ok[:T], first[None], 0)[0]
    qc = np.take_along_axis(q[:T], first[None], 0)[0]
    n = ok.shape[1]
    return {"chain0": float(okc[:, 0].mean()), "per_chain": float(okc.mean()),
            "q_select": float(okc[np.arange(n), qc.argmax(1)].mean()), "any": float(okc.any(1).mean()),
            "mean_steps": float(first.mean() + 1), "commit_share": float(cond[:T].any(0).mean())}


def summarize(ok, q, T=16):
    ok, q = _arr(ok, bool), _arr(q, np.float64)
    if ok.shape != q.shape or ok.ndim != 3 or ok.shape[0] < T:
        raise ValueError(f"expected ok and q of shape [>= {T}, N, K], got {ok.shape} and {q.shape}")
    rl = rules(q)
    return {name: read_at_commit(ok, q, rl[name], T) for name in ("fixed", "q>0", "x2")}


# ----------------------------------------------------------------------------- validation fixed@t table (M3)
def fixed_at_table(ok, q, T=16):
    """Fixed-depth table for the validation readout (experiment M3), plus the two adaptive rules at the same T.

    `fixed_at[t]` (t = 1..T) holds the first four fields of `read_at_commit(ok, q, rules(q)["fixed"], t)`: every chain is
    read at step t. `q>0` and `x2` are exactly the `summarize` entries at the full T. `per_puzzle_ok[n, t - 1]` is the
    correctness of the q_select readout of puzzle n at step t (the per-puzzle vector of the `q_select` column), so that a
    paired test can be run later without a second rollout.

    Nothing here writes; the caller decides where the table goes (and a validation readout must never see test data).
    """
    ok, q = _arr(ok, bool), _arr(q, np.float64)
    if ok.shape != q.shape or ok.ndim != 3 or ok.shape[0] < T:
        raise ValueError(f"expected ok and q of shape [>= {T}, N, K], got {ok.shape} and {q.shape}")
    rl = rules(q)
    fixed_at = {}
    for step in range(1, T + 1):
        row = read_at_commit(ok, q, rl["fixed"], step)
        fixed_at[step] = {name: row[name] for name in ("chain0", "per_chain", "q_select", "any")}
    adaptive = {name: read_at_commit(ok, q, rl[name], T) for name in ("q>0", "x2")}
    chosen = q[:T].argmax(2)  # the q_select candidate of every puzzle at every step (first index on ties)
    per_puzzle_ok = np.take_along_axis(ok[:T], chosen[:, :, None], 2)[:, :, 0].T  # [N, T]
    return {"fixed_at": fixed_at, "q>0": adaptive["q>0"], "x2": adaptive["x2"],
            "mean_steps": {name: adaptive[name]["mean_steps"] for name in adaptive},
            "per_puzzle_ok": np.ascontiguousarray(per_puzzle_ok, dtype=bool)}


def pack_per_puzzle_ok(per_puzzle_ok):
    """[N, T] bool -> hex of zlib-deflated packed bits (bit order: [T, N] rows, so the string is step-major).

    A hex string inside the one atomically replaced JSON file was chosen over a gzip'ed npz: a second file can be left
    half-written next to a finished JSON, and hex is plain ASCII with no binary payload in the record. 2048 x 16 bits are
    4 KiB raw and a few KiB as text, which is acceptable for a per-puzzle table kept for a paired test.
    """
    a = np.ascontiguousarray(np.asarray(per_puzzle_ok, dtype=bool).T)
    return zlib.compress(np.packbits(a.reshape(-1)).tobytes(), 9).hex()


def unpack_per_puzzle_ok(text, n, T):
    """Inverse of `pack_per_puzzle_ok`: [N, T] bool.

    The packed bit string is padded to a byte boundary, so a correct (n, T) gives `n * T <= bits < n * T + 8`. A looser
    check (`bits >= n * T`) would silently return a wrong array when n or T is too small; anything outside that window
    means the shape does not match the table.
    """
    bits = np.unpackbits(np.frombuffer(zlib.decompress(bytes.fromhex(text)), dtype=np.uint8))
    if not n * T <= bits.size < n * T + 8:
        raise ValueError(f"packed per-puzzle table holds {bits.size} bits, not the byte-padded N={n} x T={T}")
    return bits[: n * T].reshape(T, n).astype(bool).T
