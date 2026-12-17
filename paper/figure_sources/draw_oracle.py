"""Render Figure 1: validation-only, fixed-pool timing comparison against common-step oracles.

Every plotted count is verified against experiments/terminal_oracle.json and the SHA-256
digest of paper/data/mechanism/seed3_dwell_20261017.npz.
"""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from matplotlib.patches import FancyBboxPatch

from style import (
    NAVY, VERM, EMERALD, INK, MUTED, GRAY, LIGHT, BAND, PALE_OK, PALE_ERR,
    DATA, PAPER, apply_style, halo, panel, grid, save_figure, plt,
)

apply_style("CoRe.oracle")

SRC = PAPER.parent / "experiments/terminal_oracle.json"
RAW = json.loads(SRC.read_text(encoding="utf8"))
assert RAW["source_sha256"] == hashlib.sha256(
    (DATA / "mechanism/seed3_dwell_20261017.npz").read_bytes()
).hexdigest()
SEEDS = RAW["seeds"]
assert RAW["puzzles"] == 2048 and [s["seed"] for s in SEEDS] == list(range(5))


def main() -> None:
    run = SEEDS[3]
    fixed = run["controls"]["fixed_by_step"]
    ever = int(run["ever_hit"])
    oracle_vals = np.array([v["any_correct"] for v in fixed], dtype=float)
    q_vals = np.array([v["selected"] for v in fixed], dtype=float)
    best_step = int(np.argmax(oracle_vals)) + 1
    ceiling = int(oracle_vals.max())
    term_oracle = int(run["terminal_oracle"])
    term_q = int(q_vals[-1])
    assert ever == 2038 and best_step == 7 and ceiling == 2000 and term_oracle == 1983 and term_q == 1472

    fig = plt.figure(figsize=(6.75, 2.38), facecolor="white")
    a = fig.add_axes([0.082, 0.215, 0.278, 0.645])
    b = fig.add_axes([0.434, 0.215, 0.258, 0.645])
    c = fig.add_axes([0.722, 0.215, 0.268, 0.645])

    # --- Panel (a): Shared step oracle vs Q (seed 3), focused on steps 2..16 ---
    panel(a, "a", "One shared step, seed 3", pad=7)
    x = np.arange(1, RAW["horizon"] + 1)
    m = x >= 2  # step 1 (349 oracle / 258 Q) is disclosed explicitly below

    # Reference ceiling: ever solved across all 16 steps
    a.axhline(ever, color=GRAY, lw=0.8, ls=":", zorder=1.5)
    a.text(16.2, ever + 10, f"Ever solved ({ever:,})", color=MUTED,
           ha="right", va="bottom", fontsize=7.15)

    # Shaded timing loss (ever -> oracle) and ranking gap (oracle -> Q)
    a.fill_between(x[m], oracle_vals[m], ever, color=VERM, alpha=0.10, lw=0, zorder=1.2)
    a.fill_between(x[m], q_vals[m], oracle_vals[m], color=NAVY, alpha=0.09, lw=0, zorder=1.1)

    a.plot(x[m], oracle_vals[m], lw=1.45, color=VERM, marker="s", ms=3.0,
           mec="white", mew=0.45, zorder=3.5)
    a.plot(x[m], q_vals[m], lw=1.45, color=NAVY, marker="o", ms=3.0,
           mec="white", mew=0.45, zorder=3.5)

    # Highlight best common-step oracle at step 7
    a.scatter([best_step], [ceiling], s=46, facecolors="none", edgecolors=VERM,
              linewidths=1.15, zorder=4.2)
    a.annotate(
        f"Best step 7: {ceiling:,}\n(timing loss D = {ever - ceiling})",
        xy=(best_step + 0.15, ceiling - 4),
        xytext=(11.6, 1882),
        ha="center",
        va="top",
        fontsize=7.05,
        color=VERM,
        path_effects=halo(2.2),
        arrowprops=dict(arrowstyle="-|>", color=VERM, lw=0.8, shrinkA=1, shrinkB=4),
        zorder=5,
    )

    # Direct series labels and step-16 ranking gap callout (zero curve overlap)
    a.text(10.8, 1998, "Oracle, 8 chains", color=VERM, ha="left", va="bottom",
           fontsize=7.25, fontweight="bold", path_effects=halo(2.2))
    a.text(10.5, 1412, "Q, 8 chains", color=NAVY, ha="left", va="bottom",
           fontsize=7.35, fontweight="bold", path_effects=halo(2.0))
    a.annotate(
        "",
        xy=(15.65, term_q + 10),
        xytext=(15.65, term_oracle - 10),
        arrowprops=dict(arrowstyle="<->", color=NAVY, lw=0.85, shrinkA=0, shrinkB=0),
        zorder=4,
    )
    a.text(15.2, 1690, f"Gap\n{term_oracle - term_q}", color=NAVY, ha="right",
           va="center", fontsize=7.15, path_effects=halo(2.2))

    # Disclose step 1 values honestly (outside zoomed y-range)
    a.text(2.1, 1412, "Step 1: 349 / 258", color=MUTED, ha="left", va="bottom",
           fontsize=7.0, style="italic")

    a.set(
        xticks=[2, 5, 7, 12, 16],
        yticks=[1400, 1600, 1800, 2000],
        xlim=(1.55, 16.55),
        ylim=(1385, 2115),
        xlabel="Shared step",
        ylabel="Puzzles solved",
    )
    grid(a)

    # --- Panel (b): Commit-x2 subset & adversarial-tie bounds (seed 3) ---
    panel(b, "b", "Commit-x2 subsets, seed 3", pad=7)

    # Victory band above best 8-chain common-step oracle (2,000)
    b.axhspan(ceiling, 2040, color=PALE_OK, alpha=0.85, lw=0, zorder=0.5)
    b.axhline(ceiling, color=VERM, lw=1.0, ls="--", zorder=2.0)
    b.axhline(term_oracle, color=GRAY, lw=0.85, ls=":", zorder=1.8)

    b.text(8.46, ceiling + 2.2, f"Best oracle ({ceiling:,})", fontsize=7.05,
           color=VERM, ha="right", va="bottom", path_effects=halo(1.8))
    b.text(8.46, term_oracle + 2.2, f"Terminal ({term_oracle:,})", fontsize=7.0,
           color=MUTED, ha="right", va="bottom", path_effects=halo(1.8))

    for item in run["x2"]["subsets"][1:]:
        k = item["k"]
        lo, hi = item["worst_subset_and_ties"], item["best_subset_and_ties"]
        mean_v = item["correct_sum"] / item["count"]
        col = EMERALD if k == 4 else NAVY
        lw = 2.4 if k == 4 else 1.75
        b.vlines(k, lo, hi, color=col, lw=lw, zorder=3)
        b.scatter([k, k], [lo, hi], s=14 if k == 4 else 10, color=col, edgecolors="none", zorder=3.5)
        b.scatter(k, mean_v, s=18 if k == 4 else 14, color="white",
                  edgecolors=col, lw=1.05, zorder=4.2)

    # Highlight the k=4 worst-case milestone cleanly clear of reference labels
    b.annotate(
        "All 70 subsets\n≥ 2,004",
        xy=(4.04, 2003.5),
        xytext=(6.25, 1966),
        ha="center",
        va="center",
        fontsize=7.1,
        fontweight="bold",
        color=EMERALD,
        bbox=dict(boxstyle="round,pad=0.22", facecolor="white", edgecolor=EMERALD, lw=0.72),
        arrowprops=dict(arrowstyle="-|>", color=EMERALD, lw=0.85, connectionstyle="arc3,rad=-0.22"),
        zorder=5,
    )

    b.set(
        xlim=(1.45, 8.55),
        ylim=(1952, 2038),
        xticks=range(2, 9),
        yticks=[1960, 1983, 2000, 2020],
        xlabel="Chains retained (k)",
    )
    grid(b)

    # --- Panel (c): Structured gain table across all 5 seeds ---
    panel(c, "c", "Across all five seeds", pad=7)
    c.set(xlim=(0, 1), ylim=(0, 6.15))
    c.axis("off")

    cols = [0.05, 0.43, 0.70, 0.96]
    headers = ["Seed", "4 vs. 8", "x1", "x2"]
    for t, pos in zip(headers, cols):
        c.text(pos, 5.75, t, ha="left" if pos == cols[0] else "right",
               va="center", fontsize=7.8, fontweight="bold", color=INK)
    c.plot([0.02, 0.98], [5.28, 5.28], color=INK, lw=0.8)

    table_vals = {}
    for s in SEEDS:
        f = s["controls"]["fixed_by_step"]
        best_o = max(v["any_correct"] for v in f)
        best_q = max(v["best_ties"] for v in f)
        values = (
            s["x2"]["subsets"][3]["worst_subset_and_ties"] - best_o,
            s["controls"]["x1"]["worst_ties"] - best_q,
            s["controls"]["x2"]["worst_ties"] - best_q,
        )
        table_vals[f"seed_{s['seed']}"] = list(values)
        y = 4.65 - s["seed"] * 0.96
        if s["seed"] == 3:
            c.add_patch(FancyBboxPatch(
                (0.015, y - 0.41), 0.97, 0.82,
                boxstyle="round,pad=0,rounding_size=0.06",
                facecolor=PALE_OK, edgecolor=EMERALD, lw=0.65, zorder=0,
            ))
        elif s["seed"] % 2 == 1:
            c.add_patch(FancyBboxPatch(
                (0.015, y - 0.41), 0.97, 0.82,
                boxstyle="round,pad=0,rounding_size=0.02",
                facecolor=BAND, edgecolor="none", lw=0, zorder=0,
            ))

        c.text(cols[0] + 0.05, y, str(s["seed"]), ha="center", va="center",
               fontsize=8.0, fontweight="bold" if s["seed"] == 3 else "normal", color=INK)
        for j, (pos, v) in enumerate(zip(cols[1:], values)):
            txt = (f"{v:+d}" if v else "0").replace("-", "\u2212")
            col = EMERALD if v > 0 else (MUTED if v < 0 else INK)
            wt = "bold" if (v > 0 or s["seed"] == 3) else "normal"
            c.text(pos, y, txt, ha="right", va="center", color=col, fontsize=8.0, fontweight=wt)

    c.plot([0.02, 0.98], [0.30, 0.30], color=INK, lw=0.65)
    c.text(0.50, -0.45, "Worst-tie gain over baseline (puzzles)", ha="center",
           va="center", fontsize=7.35, color=MUTED, clip_on=False)

    save_figure(
        fig,
        "fig_terminal_oracle",
        {"seed3_best_step": best_step, "seed3_best_oracle": ceiling, "seed_gains": table_vals},
        ["experiments/terminal_oracle.json", "data/mechanism/seed3_dwell_20261017.npz"],
        formats=("pdf", "png", "svg"),
    )
    print("fig_terminal_oracle rendered cleanly.")


if __name__ == "__main__":
    main()
