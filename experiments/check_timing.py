"""Cross-check published timing tables against the archive, without rewriting it."""
from itertools import combinations
from pathlib import Path
import json
import re

import numpy as np

ROOT = Path(__file__).resolve().parents[1]


def table(file, label):
    source = (ROOT / "paper" / file).read_text(encoding="utf8")
    block = source.split(r"\label{tab:" + label + "}", 1)[1]
    body = block.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    return [[int(v) for v in re.findall(r"[+-]?\d+", row)]
            for row in body.splitlines() if "&" in row]


def verify():
    report = json.loads((ROOT / "experiments/terminal_oracle.json").read_text(encoding="utf8"))
    extremes = table("appendix/verification.tex", "extremes")
    clock = table("appendix/verification.tex", "clock")
    paired = table("sections/experiments.tex", "own")
    assert len(extremes) == len(clock) == len(paired) == len(report["seeds"]) == 5
    with np.load(ROOT / "paper/data/mechanism/seed3_dwell_20261017.npz", allow_pickle=False) as data:
        for seed, row in enumerate(report["seeds"]):
            key = f"s{seed}_final"
            ok = data[key + "_ok"][:16].transpose(1, 2, 0)
            q = data[key + "_q"][:16].transpose(1, 2, 0).astype(float)
            n, m, h = ok.shape
            assert (n, m, h) == (2048, 8, 16) and seed == row["seed"]
            # Recompute each time in a forward scan, never using the analysis helper.
            first = np.full((n, m), h - 1)
            for t in range(1, h):
                hit = (q[:, :, t] > 0) & (q[:, :, t-1] > 0)
                first = np.minimum(first, np.where(hit, t, h - 1))
            ii, jj = np.indices(first.shape)
            score, correct = q[ii, jj, first], ok[ii, jj, first]
            bounds = []
            for k in range(1, m + 1):
                scores = []
                for cols in combinations(range(m), k):
                    s, c = score[:, cols], correct[:, cols]
                    # Compare best correct vs best incorrect logit directly.
                    yes = np.where(c, s, -np.inf).max(axis=1)
                    no = np.where(c, -np.inf, s).max(axis=1)
                    scores.append((int((yes > no).sum()), int((yes >= no).sum())))
                expected = row["x2"]["subsets"][k-1]
                bounds.append((min(a for a, b in scores), max(b for a, b in scores)))
                assert bounds[-1] == (expected["worst_subset_and_ties"], expected["best_subset_and_ties"])
            fixed = np.take_along_axis(ok, q.argmax(1)[:, None, :], 1).sum((0, 1))
            oracle = ok.any(1).sum(0)
            assert extremes[seed] == [seed, ok.any((1, 2)).sum(), oracle[-1], oracle.max(),
                                      fixed[-1], fixed.max(), bounds[1][1], bounds[2][0],
                                      bounds[3][0], bounds[7][0]]
            c = row["controls"]
            rules = ["x1", "x2", "x3", "shared1", "shared2", "shared3", "peak"]
            gap = c["x1"]["worst_ties"] - max(r["best_ties"] for r in c["fixed_by_step"])
            assert clock[seed] == [seed, *(c[a]["selected"] for a in rules), gap]
            assert paired[seed] == [seed, *(c["paired"+d][key] for d in ("1", "2")
                                           for key in ("individual_only", "shared_only"))]
    print("Verified three LaTeX tables and all 1,275 x2 subset bounds.")


if __name__ == "__main__":
    verify()
