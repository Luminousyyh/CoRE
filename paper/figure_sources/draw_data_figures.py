#!/usr/bin/env python3
"""Deterministic, source-bound empirical figures for the CoRe manuscript (Figs. 3-5, 7-11).

Every plotted value is read from paper/data/ (audited tables, frozen mechanism exports,
or derived files). Shared typography, colorblind-safe palette, and automated QA guardrails
live in paper/figure_sources/style.py.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
import pandas as pd
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle, FancyArrowPatch
from matplotlib.colors import LogNorm

from style import (
    NAVY, BLUE, VERM, ORANGE, TEAL, EMERALD, GREEN, SKY, GOLD,
    INK, MUTED, GRAY, LIGHT, GRID, BAND, MIST, PALE_OK, PALE_ERR,
    RULES, SEQ_OCEAN, SEQ_CIVIDIS,
    DATA, PAPER, apply_style, halo, panel, grid, log2k, band,
    rule_handles, save_figure, plt,
)

apply_style("CoRe")
RECEIPTS: dict = {}


def read(name: str):
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def csv(name: str) -> pd.DataFrame:
    return pd.read_csv(DATA / name)


def oldarm(cohort: str, spec: str) -> pd.DataFrame:
    d = csv("audit_20261108/seed_metrics.csv")
    return d[(d.cohort == cohort) & (d.spec.str.strip() == spec)].sort_values("seed")


def _save(fig, stem: str, values: dict, sources: list[str], check_clip: bool = True):
    save_figure(fig, stem, values, sources, receipts=RECEIPTS, check_clip=check_clip)


# =============================================================================
# FIGURE 3: Competition across two training regimes (spacious 2x2 layout)
# =============================================================================
def competition() -> None:
    fig = plt.figure(figsize=(6.75, 3.82), facecolor="white")
    gs = fig.add_gridspec(
        2, 2, left=0.088, right=0.982, bottom=0.115, top=0.845,
        wspace=0.28, hspace=0.46,
    )
    vals: dict = {}

    # (a) Matched fine-tuning (n=5 parents)
    ax = fig.add_subplot(gs[0, 0])
    arms = [("random", "ft_rf_e0_rand"), ("mean", "ft_rf_e0_mean_ck"), ("winner", "ft_rf_e0")]
    ys = {r: oldarm("v6_M1a", s).k1_chain0.to_numpy() for r, s in arms}
    assert all(len(v) == 5 for v in ys.values())
    for p in range(5):
        ax.plot(range(3), [ys[r][p] for r, _ in arms], color=LIGHT, lw=0.85, zorder=1)
    for i, (r, _) in enumerate(arms):
        _, color, marker, _ = RULES[r]
        ax.scatter(np.full(5, i), ys[r], s=20, color=color, marker=marker,
                   edgecolors="white", linewidths=0.5, zorder=3.5)
        ax.plot([i - 0.24, i + 0.24], [ys[r].mean()] * 2, color=color, lw=2.0, zorder=4)
        ax.text(i + 0.28, ys[r].mean(), f"{ys[r].mean():.1f}", va="center", ha="left",
                fontsize=7.3, fontweight="bold", color=color, path_effects=halo(1.8))
    d_r, d_m = (ys["winner"] - ys["random"]).mean(), (ys["winner"] - ys["mean"]).mean()
    ax.text(
        0.03, 0.94,
        f"+{d_r:.1f} pp vs. random (5/5)\n+{d_m:.1f} pp vs. mean (5/5)",
        transform=ax.transAxes, ha="left", va="top", fontsize=7.25, color=NAVY,
        linespacing=1.22,
        bbox=dict(boxstyle="round,pad=0.24", facecolor=MIST, edgecolor=LIGHT, lw=0.55),
    )
    ax.set_xticks(range(3), ["Random", "Mean", "Winner"])
    ax.set_xlim(-0.42, 2.68)
    ax.set_ylim(24, 104)
    ax.set_yticks([30, 50, 70, 90])
    ax.set_ylabel("Test accuracy, K=1 (%)")
    grid(ax)
    panel(ax, "a", "Matched fine-tuning (n = 5)")
    vals["fine_tuning"] = {r: ys[r].tolist() for r, _ in arms}

    # (b) From scratch (n=3 independent runs per rule)
    new = csv("audit_20261116/seed_metrics.csv")
    key = {"winner": "r_rf", "random": "r_rf_rand", "mean": "r_rf_mean_ck"}
    ax = fig.add_subplot(gs[0, 1])
    ctrl_max = max(
        new[new.arm == key["random"]].k1_chain0.max(),
        new[new.arm == key["mean"]].k1_chain0.max(),
    )
    ax.axhline(ctrl_max, color=GRAY, lw=0.8, ls=":", zorder=1.5)
    ax.text(-0.42, ctrl_max + 2.2, f"Max control ({ctrl_max:.1f}%)", ha="left", va="bottom",
            fontsize=7.1, color=MUTED, path_effects=halo(1.8))

    for i, r in enumerate(["random", "mean", "winner"]):
        d = new[new.arm == key[r]].sort_values("seed")
        y = d.k1_chain0.to_numpy()
        _, color, marker, _ = RULES[r]
        ax.errorbar(i + 0.16, y.mean(), yerr=y.std(ddof=1), fmt="none",
                    ecolor=color, elinewidth=1.15, capsize=3.0, zorder=2.5)
        ax.plot([i + 0.05, i + 0.27], [y.mean()] * 2, color=color, lw=2.0, zorder=3.5)
        ax.scatter(np.full(3, i - 0.12), y, s=22, color=color, marker=marker,
                   edgecolors="white", linewidths=0.5, zorder=4)
        if r == "winner":
            offsets = {0: (0.0, 4.5), 1: (0.0, -7.0), 2: (0.0, 0.0)}
            for s, v in zip(d.seed, y):
                ax.text(i - 0.23, v + (1.5 if s == 0 else (-2.0 if s == 1 else 0.0)),
                        f"run {s} ({v:.1f})", ha="right", va="center",
                        fontsize=7.15, color=NAVY if s == 2 else MUTED,
                        fontweight="bold" if s == 2 else "normal",
                        path_effects=halo(1.8))
        vals[f"from_scratch_{r}"] = y.tolist()

    ax.text(0.03, 0.08, "Non-overlap fails (run 2 < max control)",
            transform=ax.transAxes, ha="left", va="bottom", fontsize=7.1,
            style="italic", color=MUTED)
    ax.set_xticks(range(3), ["Random", "Mean", "Winner"])
    ax.set_xlim(-0.48, 2.52)
    ax.set_ylim(24, 104)
    ax.set_yticks([30, 50, 70, 90])
    ax.set_ylabel("Test accuracy, K=1 (%)")
    grid(ax)
    panel(ax, "b", "From scratch (n = 3)")

    # (c) Pool scaling (from-scratch runs)
    pool = csv("derived/fromscratch_pool_scaling.csv")
    ks = np.array([1, 2, 4, 8, 16, 32])
    ax = fig.add_subplot(gs[1, 0])
    ax.axvline(4, color=EMERALD, lw=0.8, ls="--", alpha=0.65, zorder=1.2)
    ax.text(4.35, 44.5, "K ≥ 4: all winner\nruns > all controls", ha="left", va="bottom",
            fontsize=7.05, color=EMERALD, path_effects=halo(1.8))
    for r, (_, color, marker, ls) in RULES.items():
        d = pool[pool.rule == r]
        q = d.pivot(index="seed", columns="K", values="q_select")[ks].to_numpy()
        a = d.pivot(index="seed", columns="K", values="any")[ks].to_numpy()
        band(ax, ks, q, color, marker, ls="-", lw=1.45, ms=3.8, alpha=0.14)
        band(ax, ks, a, color, None, ls=":", lw=1.1, alpha=0)
        vals[f"pool_{r}"] = {"q_select": q.tolist(), "any": a.tolist()}
    log2k(ax)
    ax.set_ylim(42, 103)
    ax.set_yticks([50, 70, 90, 100])
    ax.set_xlabel("Evaluation chains K")
    ax.set_ylabel("Test accuracy (%)")
    grid(ax)
    panel(ax, "c", "Pool scaling from scratch")

    # (d) Validation training dynamics (from-scratch runs)
    val = csv("derived/fromscratch_validation.csv")
    ax = fig.add_subplot(gs[1, 1])
    for r, (_, color, marker, ls) in RULES.items():
        for s in range(3):
            d = val[(val.rule == r) & (val.seed == s)].sort_values("update")
            bold = (r == "winner" and s == 2)
            is_win = (r == "winner")
            ax.plot(
                d["update"] / 1000.0, d.chain0,
                color=color,
                lw=1.85 if bold else (1.15 if is_win else 0.88),
                ls="-" if is_win else ls,
                alpha=1.0 if bold else (0.85 if is_win else 0.50),
                marker=marker,
                ms=3.0 if bold else (2.3 if is_win else 1.8),
                mec="white", mew=0.35,
                zorder=4 if bold else (3 if is_win else 2),
            )
    w2 = val[(val.rule == "winner") & (val.seed == 2)].set_index("update").chain0
    peak = int(w2.idxmax())
    ax.annotate(
        f"run 2 peak: {w2[peak]:.1f}%",
        xy=(peak / 1000.0, w2[peak]),
        xytext=(24.0, 93.0),
        ha="center", va="center", fontsize=7.15, fontweight="bold", color=NAVY,
        path_effects=halo(2.0),
        arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.8, shrinkA=1, shrinkB=3),
        zorder=5,
    )
    ax.annotate(
        f"final: {w2.iloc[-1]:.1f}%",
        xy=(w2.index[-1] / 1000.0, w2.iloc[-1]),
        xytext=(64.0, 34.0),
        ha="right", va="center", fontsize=7.15, fontweight="bold", color=NAVY,
        path_effects=halo(2.0),
        arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.8, shrinkA=1, shrinkB=3),
        zorder=5,
    )
    ax.set_xlim(-2, 68)
    ax.set_xticks([0, 20, 40, 60])
    ax.set_ylim(0, 103)
    ax.set_yticks([0, 25, 50, 75, 100])
    ax.set_xlabel("Training updates (thousands)")
    ax.set_ylabel("Validation, chain 0 (%)")
    grid(ax)
    panel(ax, "d", "Validation dynamics from scratch")
    vals["validation_winner_seed2"] = {"peak_update": peak, "peak": float(w2[peak]), "final": float(w2.iloc[-1])}

    fig.legend(
        handles=rule_handles(include_oracle_styles=True),
        loc="upper center", ncol=5, bbox_to_anchor=(0.53, 0.985),
        columnspacing=1.3, handletextpad=0.45, fontsize=7.7,
    )
    _save(
        fig, "fig_competition", vals,
        [
            "data/audit_20261108/seed_metrics.csv",
            "data/audit_20261116/seed_metrics.csv",
            "data/derived/fromscratch_pool_scaling.csv",
            "data/derived/fromscratch_validation.csv",
        ],
    )


# =============================================================================
# FIGURE 4: Readout preserves a transient answer (PCA + 4 boards + q & error)
# =============================================================================
def _draw_sudoku(ax, pred, inputs, labels, title: str, highlight_ok: bool = False) -> None:
    pred = np.asarray(pred).reshape(9, 9)
    inputs = np.asarray(inputs).reshape(9, 9)
    labels = np.asarray(labels).reshape(9, 9)
    solved = bool(np.array_equal(pred, labels))
    for r in range(9):
        for c in range(9):
            wrong = bool(pred[r, c] != labels[r, c])
            given = bool(inputs[r, c] > 1)
            bg = PALE_ERR if wrong else (MIST if given else (PALE_OK if solved else "white"))
            ax.add_patch(Rectangle((c, r), 1, 1, facecolor=bg, edgecolor="none", zorder=1))
            ax.text(
                c + 0.5, r + 0.54, str(int(pred[r, c]) - 1),
                ha="center", va="center", fontsize=7.1,
                fontweight="bold" if (given or wrong) else "normal",
                color=VERM if wrong else (INK if given else (EMERALD if solved else NAVY)),
                zorder=3,
            )
    for j in range(10):
        lw = 0.95 if j % 3 == 0 else 0.25
        col = (EMERALD if (solved and highlight_ok and j in (0, 9)) else INK) if j % 3 == 0 else "#94A3B8"
        ax.plot([j, j], [0, 9], color=col, lw=lw, zorder=4)
        ax.plot([0, 9], [j, j], color=col, lw=lw, zorder=4)
    if solved and highlight_ok:
        ax.add_patch(Rectangle((0, 0), 9, 9, facecolor="none", edgecolor=EMERALD, lw=1.6, zorder=5, clip_on=False))
    ax.set_xlim(-0.08, 9.08)
    ax.set_ylim(9.08, -0.08)
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(
        title, fontsize=7.65, pad=4.0,
        color=EMERALD if solved else INK,
        fontweight="bold" if solved else "normal",
    )


def readout_dynamics() -> None:
    z = np.load(DATA / "mechanism/seed3_traj_20261016.npz")
    meta = read("mechanism/seed3_traj_20261016.json")
    var_r = meta["models"]["s3_final"]["part_b"]["0"]["pca_var_ratio"]
    p = "s3_final_p0_"
    coords, ok, q, err = z[p + "coords"], z[p + "ok"][:, 0], z[p + "q"][:, 0], z[p + "cell_err"][:, 0] * 100
    assert coords.shape == (17, 32, 2) and np.array_equal(np.flatnonzero(ok) + 1, np.arange(2, 7))
    commit = next(t + 1 for t in range(1, 16) if q[t - 1] > 0 and q[t] > 0)
    assert commit == 3

    fig = plt.figure(figsize=(6.75, 3.82), facecolor="white")

    # (a) Latent PCA trajectory with directional arrows & exact variance explained
    ax = fig.add_axes([0.045, 0.195, 0.238, 0.715])
    for c in range(32):
        ax.plot(coords[:, c, 0], coords[:, c, 1], color=LIGHT, lw=0.45, alpha=0.35, zorder=1)
    # Chain 0 segments with directional arrows on key transitions
    ax.plot(coords[:, 0, 0], coords[:, 0, 1], color=INK, lw=1.2, zorder=3)
    for step_idx in (0, 2, 6, 14):
        p_a, p_b = coords[step_idx, 0], coords[step_idx + 1, 0]
        if np.hypot(*(p_b - p_a)) > 0.5:
            mid = 0.55 * p_b + 0.45 * p_a
            ax.add_patch(FancyArrowPatch(
                p_a, mid, arrowstyle="-|>", color=INK, lw=0.9, mutation_scale=7.0,
                shrinkA=2, shrinkB=0, zorder=4.2,
            ))
    ax.scatter(*coords[0, 0], marker="^", s=30, facecolor="white", edgecolor=INK, linewidth=0.9, zorder=4.5)
    for t in range(16):
        good = bool(ok[t])
        ax.scatter(
            *coords[t + 1, 0],
            marker="o" if good else "s",
            s=22 if (t + 1) in (1, 3, 7, 16) else 15,
            color=EMERALD if good else VERM,
            edgecolors="white", linewidths=0.45, zorder=5,
        )
    # Ring step 3 commit
    ax.scatter(*coords[3, 0], s=62, facecolors="none", edgecolors=EMERALD, linewidths=1.15, zorder=5.5)
    for t, off in [(1, (-11, -11)), (3, (8, -2)), (7, (7, 2)), (16, (5, -11))]:
        ax.annotate(
            f"t={t}" if t in (1, 3) else str(t),
            coords[t, 0], xytext=off, textcoords="offset points",
            fontsize=7.35, color=EMERALD if t == 3 else INK, fontweight="bold",
            path_effects=halo(2.2), zorder=6,
        )
    ax.set_xticks([])
    ax.set_yticks([])
    ax.set_xlabel(f"PC 1 ({var_r[0] * 100:.1f}%)")
    ax.set_ylabel(f"PC 2 ({var_r[1] * 100:.1f}%)")
    ax.legend(
        handles=[
            Line2D([], [], ls="none", marker="o", color=EMERALD, ms=4.3, label="Correct"),
            Line2D([], [], ls="none", marker="s", color=VERM, ms=4.3, label="Wrong"),
            Line2D([], [], ls="none", marker="^", mfc="white", mec=INK, ms=4.5, label="Start"),
        ],
        loc="upper center", bbox_to_anchor=(0.50, -0.105),
        ncol=3, columnspacing=0.6, handletextpad=0.15, handlelength=0.9, fontsize=7.25,
    )
    ax.margins(0.115)
    panel(ax, "a", "Latent trajectory", pad=7)

    # (b) Four enlarged Sudoku snapshots with exact cell error counts
    lbl = z["puz0_labels"]
    snaps = [1, 3, 7, 16]
    role_text = {
        1: "Step 1 · 3 wrong",
        3: "Step 3 · solved",
        7: "Step 7 · 45 wrong",
        16: "Step 16 · 30 wrong",
    }
    for j, t in enumerate(snaps):
        pred_t = z[p + "pred"][t - 1, 0]
        wrong_cnt = int((pred_t != lbl).sum())
        assert wrong_cnt == {1: 3, 3: 0, 7: 45, 16: 30}[t]
        bx = fig.add_axes([0.320 + j * 0.168, 0.535, 0.156, 0.320])
        _draw_sudoku(bx, pred_t, z["puz0_inputs"], lbl, role_text[t], highlight_ok=(t == 3))
    fig.text(0.320, 0.935, "(b)  Chain 0 predictions at four steps", fontsize=9.0, fontweight="bold", color=INK)

    # (c) Correctness logit & (d) Cell error (%) aligned with vertical step guides
    steps = np.arange(1, 17)
    cx = fig.add_axes([0.365, 0.312, 0.612, 0.145])
    dx = fig.add_axes([0.365, 0.098, 0.612, 0.145], sharex=cx)
    for a in (cx, dx):
        a.axvspan(1.5, 6.5, color=PALE_OK, alpha=0.85, lw=0, zorder=0)
        for st in snaps:
            a.axvline(st, color=EMERALD if st == 3 else LIGHT, lw=0.75, ls="--", zorder=0.8)
        grid(a)

    cx.axhline(0, color=GRAY, lw=0.75, zorder=1.2)
    cx.plot(steps, q, color=INK, lw=1.1, zorder=2.5)
    for t in range(16):
        good = bool(ok[t])
        cx.scatter(t + 1, q[t], marker="o" if good else "s", s=16,
                   color=EMERALD if good else VERM, edgecolors="white", linewidths=0.35, zorder=3.5)
    cx.scatter(commit, q[commit - 1], s=52, facecolors="none", edgecolors=EMERALD, linewidths=1.1, zorder=4)
    cx.annotate("commit (t=3)", (commit, q[commit - 1]), xytext=(16, 4), textcoords="offset points",
                ha="left", va="bottom", fontsize=7.1, fontweight="bold", color=EMERALD, path_effects=halo(1.8))
    cx.annotate("first exit (t=7)", (7, q[6]), xytext=(9, -2), textcoords="offset points",
                ha="left", va="center", fontsize=7.1, color=VERM, path_effects=halo(1.8))
    cx.text(15.85, q[-1] + 2.0, f"q={q[-1]:+.1f}", ha="right", va="bottom",
            fontsize=7.05, fontweight="bold", color=VERM, path_effects=halo(1.8))
    cx.set_ylim(-10.5, 10.5)
    cx.set_yticks([-8, 0, 8])
    cx.set_ylabel("q logit", labelpad=2)
    plt.setp(cx.get_xticklabels(), visible=False)
    panel(cx, "c", "Correctness logit", pad=3.5, fontsize=8.5)

    dx.fill_between(steps, 0, err, color=NAVY, alpha=0.10, lw=0, zorder=1.5)
    dx.plot(steps, err, color=NAVY, lw=1.25, marker="o", ms=2.8, mfc=NAVY, mec="white", mew=0.35, zorder=3)
    dx.set_ylim(-4, 66)
    dx.set_yticks([0, 30, 60])
    dx.set_ylabel("Error (%)", labelpad=2)
    dx.set_xlim(0.55, 16.45)
    dx.set_xticks([1, 3, 7, 16])
    dx.set_xlabel("Supervision step", labelpad=1.5)
    panel(dx, "d", "Cell error (%)", pad=3.5, fontsize=8.5)

    _save(
        fig, "fig_readout_dynamics",
        {
            "puzzle": 0, "chain": 0, "correct_steps": (np.flatnonzero(ok) + 1).tolist(),
            "commit_step": commit, "q": q.tolist(), "cell_error_pct": err.tolist(),
        },
        ["data/mechanism/seed3_traj_20261016.npz", "data/mechanism/seed3_traj_20261016.json"],
    )


# =============================================================================
# FIGURE 5: Cross-task metrics (Maze-Unique + Game-of-24 + Game-of-24 by model)
# =============================================================================
def cross_task() -> None:
    fig = plt.figure(figsize=(6.75, 2.68), facecolor="white")
    gs = fig.add_gridspec(
        1, 3, left=0.075, right=0.985, bottom=0.195, top=0.855,
        wspace=0.46, width_ratios=[1.08, 1.02, 1.18],
    )
    vals: dict = {}
    ks = np.array([1, 2, 4, 8, 16, 32])

    # (a) Maze-Unique
    ax = fig.add_subplot(gs[0])
    maze = csv("derived/maze_pool_scaling.csv")
    styles = [
        ("any", "--", None, "CoRe, any correct", TEAL),
        ("q_select", "-", "o", "CoRe, Q-selected", NAVY),
        ("chain0", ":", "D", "CoRe, chain 0", SKY),
    ]
    for col, ls, marker, label, color in styles:
        rows = maze.pivot(index="seed", columns="K", values=col)[ks].to_numpy()
        y_mean = band(
            ax, ks, rows, color, marker, label=label, ls=ls,
            lw=1.45 if ls == "-" else 1.1, ms=3.4, alpha=0.15 if ls == "-" else 0,
        )
        vals[f"maze_{col}"] = rows.tolist()
        if col == "any":
            ax.text(32, y_mean[-1] + 2.5, f"{y_mean[-1]:.1f}", ha="right", va="bottom",
                    fontsize=7.2, fontweight="bold", color=color)
        elif col == "q_select":
            ax.text(8, y_mean[3] + 3.2, f"peak {y_mean[3]:.1f}", ha="center", va="bottom",
                    fontsize=7.1, fontweight="bold", color=color, path_effects=halo(1.8))

    trm = oldarm("v5_M4", "mz_trm").k1_chain0.to_numpy()
    assert len(trm) == 3
    ax.errorbar(1.0, trm.mean(), yerr=trm.std(ddof=1), fmt="D", ms=3.8, color=GRAY,
                mfc="white", mec=GRAY, capsize=2.4, lw=1.05, zorder=4, label="TRM, K=1")
    ax.scatter(np.full(3, 1.24), trm, s=11, color=GRAY, edgecolors="white", lw=0.35, zorder=4)
    vals["maze_trm_k1"] = trm.tolist()
    log2k(ax, left_factor=1.55, right_factor=1.32)
    ax.set_ylim(0, 104)
    ax.set_yticks([0, 25, 50, 75, 100])
    ax.set_xlabel("Evaluation chains K")
    ax.set_ylabel("Test accuracy (%)")
    grid(ax)
    ax.legend(loc="lower right", handlelength=1.6, fontsize=7.15)
    panel(ax, "a", "Maze-Unique")

    # (b) Game-of-24 scaling (n=4 episodic K=16)
    game = csv("audit_20261108/game24_seeds.csv")
    game["spec"] = game.spec.str.strip()
    ep = game[game.spec == "g16_compact"]
    assert sorted(ep.seed.unique()) == [0, 1, 2, 3]
    ax = fig.add_subplot(gs[1])
    for col, ls, marker, label, color in [
        ("Verifier_at_K", "-", "o", "Verifier-selected", NAVY),
        ("strict_first", ":", "D", "First candidate", TEAL),
    ]:
        rows = ep.pivot(index="seed", columns="K", values=col)[ks].to_numpy()
        y_mean = band(ax, ks, rows, color, marker, label=label, ls=ls, lw=1.45, ms=3.5, alpha=0.15)
        vals[f"game_{col}"] = rows.tolist()
    # Direct right-edge badges + gap arrow at K=32
    v32 = float(np.mean(vals["game_Verifier_at_K"], axis=0)[-1])
    f32 = float(np.mean(vals["game_strict_first"], axis=0)[-1])
    ax.annotate(f"{v32:.1f}%", (32, v32), xytext=(-2, 6), textcoords="offset points",
                ha="right", color=NAVY, fontsize=7.4, fontweight="bold")
    ax.annotate(f"{f32:.1f}%", (32, f32), xytext=(-2, -10.5), textcoords="offset points",
                ha="right", color=TEAL, fontsize=7.4, fontweight="bold")
    log2k(ax)
    ax.set_ylim(0, 49)
    ax.set_yticks([0, 15, 30, 45])
    ax.set_xlabel("Evaluation chains K")
    ax.set_ylabel("Test accuracy (%)", labelpad=1.5)
    grid(ax)
    ax.legend(loc="upper left", fontsize=7.25)
    panel(ax, "b", "Game-of-24 (n = 4)")

    # (c) Game-of-24 by training configuration (K=8, seed 0)
    ax = fig.add_subplot(gs[2])
    arms = [
        ("g16_compact", "Episodic, 16"),
        ("g16_refill", "Refill, 16"),
        ("g8_compact", "Episodic, 8"),
        ("g8_refill", "Refill, 8"),
        ("g1_compact", "Episodic, 1"),
        ("g1_refill", "Refill, 1"),
        ("trm_g24", "TRM"),
    ]
    # Alternating group bands for 16 / 8 / 1 chain pairs
    ax.axhspan(-0.48, 1.48, color=BAND, lw=0, zorder=0)
    ax.axhspan(3.52, 5.48, color=BAND, lw=0, zorder=0)
    ax.axhline(5.52, color=LIGHT, lw=0.75, ls="--", zorder=0.5)

    rows_out = []
    for i, (spec, label) in enumerate(arms):
        d = game[(game.spec == spec) & (game.seed == 0) & (game.K == (1 if spec == "trm_g24" else 8))]
        assert len(d) == 1, spec
        f_val, v_val = float(d.strict_first.iloc[0]), float(d.Verifier_at_K.iloc[0])
        rows_out.append((label, f_val, v_val))
        color = GRAY if spec == "trm_g24" else NAVY
        ax.plot([f_val, v_val], [i, i], color=SKY if spec != "trm_g24" else LIGHT, lw=1.8, zorder=2)
        ax.scatter(f_val, i, s=22, marker="D", facecolor="white", edgecolor=color, linewidth=1.0, zorder=3.5)
        ax.scatter(v_val, i, s=24, marker="o", color=color, edgecolors="white", linewidths=0.45, zorder=4)
        if spec != "trm_g24":
            ax.text(v_val + 1.1, i, f"{v_val:.1f}", va="center", ha="left", fontsize=7.0, color=NAVY)
        else:
            ax.text(v_val + 1.1, i, f"{v_val:.1f}", va="center", ha="left", fontsize=7.0, color=MUTED)
    vals["game_single_run"] = rows_out
    ax.set_yticks(range(len(arms)), [a[1] for a in arms])
    ax.invert_yaxis()
    ax.set_xlim(0, 38)
    ax.set_xticks([0, 10, 20, 30])
    ax.set_xlabel("Test accuracy, K=8 (%)")
    grid(ax, "x")
    panel(ax, "c", "Game-of-24 by model")
    ax.legend(
        handles=[
            Line2D([], [], ls="none", marker="D", mfc="white", mec=NAVY, ms=4.2, label="First"),
            Line2D([], [], ls="none", marker="o", color=NAVY, ms=4.4, label="Verifier"),
        ],
        loc="lower right", fontsize=7.15, handlelength=0.8,
    )
    _save(
        fig, "fig_cross_task", vals,
        ["data/derived/maze_pool_scaling.csv", "data/audit_20261108/seed_metrics.csv", "data/audit_20261108/game24_seeds.csv"],
    )


# =============================================================================
# FIGURE 7 (Appendix): Training exposure, residency (+ floor), and dwell
# =============================================================================
def training_exposure() -> None:
    v = read("mechanism/visual_data.json")
    runs = v["training"]["runs"]
    fig, axes = plt.subplots(2, 2, figsize=(6.75, 4.48), facecolor="white")
    fig.subplots_adjust(left=0.092, right=0.980, bottom=0.125, top=0.930, hspace=0.58, wspace=0.36)

    for ax, key_col, ylabel, letter, title in [
        (axes[0, 0], "fresh_smooth", "Fresh examples / update", "a", "Fresh examples over training"),
        (axes[0, 1], "residency_smooth", "Slot residency (updates)", "b", "Slot residency vs. floor"),
    ]:
        for seed in range(5):
            r = runs[f"r_rf_s{seed}"]
            hot = (seed == 3)
            ax.plot(
                np.asarray(r["update"]) / 1000.0, r[key_col],
                color=VERM if hot else GRAY,
                lw=1.75 if hot else 0.9,
                alpha=1.0 if hot else 0.62,
                zorder=3.5 if hot else 2,
            )
        ax.set_xlabel("Training update (thousands)")
        ax.set_ylabel(ylabel)
        ax.set_xticks([0, 20, 40, 60])
        grid(ax)
        panel(ax, letter, title)

    axes[0, 0].legend(
        handles=[
            Line2D([], [], color=VERM, lw=1.75, label="Degraded (seed 3)"),
            Line2D([], [], color=GRAY, lw=1.0, label="Healthy (seeds 0, 1, 2, 4)"),
        ],
        loc="upper left", fontsize=7.3,
    )
    # Add theoretical exploration floor E_eps[T] = 1.1102 in Panel (b)
    axes[0, 1].axhline(1.1102, color=NAVY, lw=1.0, ls="--", zorder=2.5)
    axes[0, 1].text(64, 1.55, r"Exploration floor $\mathbb{E}_\varepsilon[T]=1.11$",
                    ha="right", va="bottom", fontsize=7.15, color=NAVY, path_effects=halo(1.8))
    axes[0, 1].set_ylim(0.5, 16.5)
    axes[0, 1].set_yticks([2, 5, 10, 15])

    # (c) Fine-tuning exposure
    ax = axes[1, 0]
    exposure = {}
    arms = [
        ("local_reference", "ft_b0", "Episodic"),
        ("local_reference", "ft_rf_e0", "Refill"),
        ("lab3090_e2e6_20261024", "ft_b0_cb", "Reweighted"),
        ("lab3090_e2e6_20261024", "ft_b0_x4", "Episodic 4x"),
    ]
    for i, (cohort, spec, label) in enumerate(arms):
        y = oldarm(cohort, spec).fresh_examples.to_numpy() / 1000.0
        exposure[label] = y.tolist()
        col = NAVY if label == "Refill" else GRAY
        ax.scatter(i + np.linspace(-0.11, 0.11, len(y)), y, s=20, color=col,
                   edgecolors="white", linewidths=0.45, zorder=3.5)
        ax.plot([i - 0.26, i + 0.26], [y.mean()] * 2, color=INK, lw=1.6, zorder=4)
        ax.annotate(f"{y.mean():.1f}k", (i, y.max()), xytext=(0, 5), textcoords="offset points",
                    ha="center", va="bottom", color=NAVY if label == "Refill" else MUTED,
                    fontsize=7.4, fontweight="bold" if label == "Refill" else "normal")
    ax.set_xticks(range(4), [f"{a[2]}\n(n={len(exposure[a[2]])})" for a in arms])
    ax.set_ylim(0, 345)
    ax.set_ylabel("Fresh examples (thousands)")
    grid(ax)
    panel(ax, "c", "Fine-tuning exposure")

    # (d) Long dwell gap: training replay vs EMA evaluation
    ax = axes[1, 1]
    train = [v["dwell"]["training_exposure"][f"r_rf_s{s}"]["dwell3_share"] for s in [2, 3, 4]]
    ev = [v["dwell"]["eval_exposure"][f"s{s}_final"] for s in [2, 3, 4]]
    for i, (a_val, b_val) in enumerate(zip(train, ev)):
        ax.plot([a_val, b_val], [i, i], color=SKY, lw=1.8, zorder=1.5)
        ax.scatter(a_val, i, s=28, marker="D", facecolor="white", edgecolor=NAVY, linewidth=1.0, zorder=3.5)
        ax.scatter(b_val, i, s=30, marker="o", color=NAVY, edgecolors="white", linewidths=0.45, zorder=4)
        ax.annotate(f"{a_val:.2f}%", (a_val, i), xytext=(0, 6), textcoords="offset points",
                    ha="center", fontsize=7.1, color=MUTED)
        ax.annotate(f"{b_val:.1f}%", (b_val, i), xytext=(0, 6), textcoords="offset points",
                    ha="center", fontsize=7.1, fontweight="bold", color=NAVY)
        mid_g = np.sqrt(a_val * b_val)
        ax.text(mid_g, i + 0.22, f"{b_val / a_val:.0f}×", ha="center", va="bottom",
                fontsize=7.1, fontweight="bold", color=EMERALD)
    ax.set_yticks(range(3), ["Seed 2", "Seed 3", "Seed 4"])
    ax.set_xscale("log")
    ax.set_xlim(0.28, 175)
    ax.set_xticks([0.5, 2, 10, 50, 100], ["0.5", "2", "10", "50", "100"])
    ax.minorticks_off()
    ax.set_ylim(-0.55, 2.95)
    ax.set_xlabel("Correct chain-steps with dwell ≥ 3 (%)")
    grid(ax, "x")
    panel(ax, "d", "Long dwell: training vs. evaluation")
    ax.legend(
        handles=[
            Line2D([], [], ls="none", marker="D", mfc="white", mec=NAVY, ms=4.2, label="Training replay"),
            Line2D([], [], ls="none", marker="o", color=NAVY, ms=4.4, label="Evaluation"),
        ],
        loc="upper left", ncol=2, handletextpad=0.3, fontsize=7.2,
    )
    _save(
        fig, "fig_training_exposure",
        {"fine_tune_fresh_thousands": exposure, "dwell3_train": train, "dwell3_eval": ev},
        ["data/mechanism/visual_data.json", "data/audit_20261108/seed_metrics.csv"],
    )


# =============================================================================
# FIGURE 8 (Appendix): Parameter-space loss slices (cividis + haloed markers)
# =============================================================================
def parameter_slices() -> None:
    z = np.load(DATA / "mechanism/parameter_landscape.npz")
    fig, axes = plt.subplots(2, 2, figsize=(6.75, 5.15), facecolor="white")
    fig.subplots_adjust(left=0.095, right=0.835, bottom=0.095, top=0.875, wspace=0.20, hspace=0.40)
    vals: dict = {}

    for row, (field, label) in enumerate([
        ("task", "Winner task loss (log)"),
        ("q", "Correctness loss, all chains (log)"),
    ]):
        a, b = z["s2_" + field], z["s3_" + field]
        lo, hi = float(min(a.min(), b.min())), float(max(a.max(), b.max()))
        norm = LogNorm(lo, hi)
        levels = np.geomspace(lo, hi, 7)[1:-1]
        for col, (seed, arr) in enumerate([(2, a), (3, b)]):
            ax = axes[row, col]
            mesh = ax.pcolormesh(
                z["alpha"], z["beta"], arr, cmap=SEQ_CIVIDIS, norm=norm,
                shading="auto", edgecolors="face", linewidth=0.04,
            )
            ax.contour(z["alpha"], z["beta"], arr, levels=levels, colors="white", linewidths=0.65, alpha=0.82)
            i, j = np.unravel_index(np.argmin(arr), arr.shape)
            # High-contrast white-haloed markers visible over both dark and light zones
            ax.plot(0, 0, marker="+", ms=7.2, color=INK, mew=1.5,
                    path_effects=halo(2.8, "white"), zorder=5)
            ax.plot(z["alpha"][j], z["beta"][i], marker="o", ms=6.2,
                    mfc="none", mec=VERM, mew=1.45,
                    path_effects=halo(2.6, "white"), zorder=5)
            for sp in ("top", "right"):
                ax.spines[sp].set_visible(True)
                ax.spines[sp].set_color("#64748B")
            ax.set_aspect("equal")
            ax.set_xticks([-1, 0, 1])
            ax.set_yticks([-1, 0, 1])
            ax.set_xlabel("Direction α")
            if col == 0:
                ax.set_ylabel("Direction β")
            role = "Healthy" if seed == 2 else "Degraded"
            panel(ax, "abcd"[row * 2 + col], f"{role} · seed {seed} (min {arr.min():.3g})", pad=5.5, fontsize=8.4)
            vals[f"s{seed}_{field}"] = {
                "min": float(arr.min()), "max": float(arr.max()),
                "grid_argmin": [float(z["alpha"][j]), float(z["beta"][i])],
            }
        cb_ax = fig.add_axes([0.865, 0.545 if row == 0 else 0.095, 0.020, 0.330])
        cb = fig.colorbar(mesh, cax=cb_ax)
        cb.set_label(label, fontsize=7.9)
        cb.ax.tick_params(labelsize=7.3)
        ticks = [x for x in [0.001, 0.01, 0.1, 1, 2, 3] if lo <= x <= hi]
        cb.set_ticks(ticks, labels=[f"{x:g}" for x in ticks])
        cb.ax.minorticks_off()

    fig.legend(
        handles=[
            Line2D([], [], ls="none", marker="+", ms=7.0, color=INK, mew=1.4, label="Unperturbed parameters (0, 0)"),
            Line2D([], [], ls="none", marker="o", ms=6.0, mfc="none", mec=VERM, mew=1.35, label="Grid minimum"),
        ],
        loc="upper center", ncol=2, bbox_to_anchor=(0.48, 0.975), columnspacing=1.8, fontsize=7.8,
    )
    _save(fig, "fig_parameter_slices", vals, ["data/mechanism/parameter_landscape.npz", "data/mechanism/parameter_landscape.json"])


# =============================================================================
# FIGURE 9 (Appendix): Trajectories & dwell diagnostics (with top shared legend)
# =============================================================================
def _highlight(ok: np.ndarray) -> int:
    left = [c for c in range(ok.shape[1]) if ok[:, c].any() and not ok[-1, c]]
    good = np.flatnonzero(ok[-1])
    return left[0] if left else (int(good[0]) if len(good) else 0)


def trajectory_dwell() -> None:
    z = np.load(DATA / "mechanism/seed3_traj_20261016.npz")
    meta = read("mechanism/seed3_traj_20261016.json")
    v = read("mechanism/visual_data.json")["dwell"]
    ci = read("derived/dwell_intervals.json")
    fig = plt.figure(figsize=(6.75, 6.45), facecolor="white")
    vals: dict = {}
    gs = fig.add_gridspec(
        3, 4, left=0.082, right=0.982, bottom=0.075, top=0.875,
        hspace=0.66, wspace=0.26, height_ratios=[1.0, 1.0, 1.18],
    )

    for row, (model, name) in enumerate([("s3_final", "Degraded"), ("s2_final", "Healthy")]):
        for col, puzzle in enumerate([0, 78, 978, 447]):
            ax = fig.add_subplot(gs[row, col])
            p = f"{model}_p{puzzle}_"
            coords, ok = z[p + "coords"], z[p + "ok"]
            chain = _highlight(ok)
            for c in range(32):
                ax.plot(coords[:, c, 0], coords[:, c, 1], color=LIGHT, lw=0.45, alpha=0.30, zorder=1)
            ax.plot(coords[:, chain, 0], coords[:, chain, 1], color=INK, lw=1.1, zorder=3)
            ax.scatter(coords[0, :, 0], coords[0, :, 1], marker="^", s=8,
                       facecolors="white", edgecolors=INK, linewidths=0.35, zorder=3.2)
            ax.scatter(coords[-1, :, 0], coords[-1, :, 1], marker="D", s=10,
                       c=[EMERALD if t else VERM for t in ok[-1]], edgecolors="white", linewidths=0.28, zorder=3.6)
            for t in range(16):
                good = bool(ok[t, chain])
                ax.scatter(*coords[t + 1, chain], marker="o" if good else "s", s=8.5,
                           color=EMERALD if good else VERM, edgecolors="white", linewidths=0.22, zorder=4.2)
            var = sum(meta["models"][model]["part_b"][str(puzzle)]["pca_var_ratio"])
            panel(ax, "abcdefgh"[row * 4 + col], f"{name} · #{puzzle}", pad=21, fontsize=8.3)
            ax.margins(0.09)
            ax.text(0, 1.125, f"{int(ok[-1].sum())}/32 ok · PCs {var * 100:.0f}%",
                    transform=ax.transAxes, ha="left", va="bottom", fontsize=7.05, color=MUTED)
            # Step-16 outcome barcode strip (32 chains)
            for i, success in enumerate(ok[-1]):
                ax.add_patch(Rectangle(
                    (i / 32.0, 1.028), 0.024, 0.056 if success else 0.026,
                    facecolor=EMERALD if success else VERM, edgecolor="none",
                    transform=ax.transAxes, clip_on=False,
                ))
            ax.set_xticks([])
            ax.set_yticks([])
            ax.set_xlabel("PC 1", labelpad=1.5)
            if col == 0:
                ax.set_ylabel("PC 2")
            vals[f"{model}_p{puzzle}"] = {"highlight_chain": chain, "correct_t16": int(ok[-1].sum()), "variance": var}

    # Shared top legend for PCA symbols & step-16 strip
    fig.legend(
        handles=[
            Line2D([], [], ls="none", marker="^", mfc="white", mec=INK, ms=4.5, label="Start"),
            Line2D([], [], ls="none", marker="D", color=GRAY, ms=4.3, label="Final state"),
            Line2D([], [], ls="none", marker="o", color=EMERALD, ms=4.3, label="Correct (tall bar)"),
            Line2D([], [], ls="none", marker="s", color=VERM, ms=4.3, label="Wrong (short bar)"),
        ],
        loc="upper center", ncol=4, bbox_to_anchor=(0.52, 0.988),
        columnspacing=1.2, handletextpad=0.35, fontsize=7.55,
    )

    # (i) Escape hazard by dwell with explicit 0-observed floor band
    ax = fig.add_subplot(gs[2, :2])
    floor = 0.0045
    x = np.arange(1, 11)
    ax.axhline(0.0072, color=LIGHT, lw=0.7, ls=":", zorder=1)
    ax.axhspan(floor / 1.55, 0.0072, color=BAND, lw=0, zorder=0)
    for model, label, color, marker in [
        ("s3_final", "Degraded (seed 3)", VERM, "o"),
        ("s2_final", "Healthy (seed 2)", NAVY, "s"),
        ("s4_final", "Healthy (seed 4)", SKY, "^"),
    ]:
        h = ci["hazard"][model]
        pct, lo, hi = np.array(h["pct"]), np.array(h["lo"]), np.array(h["hi"])
        pos = pct > 0
        ax.errorbar(
            x[pos], pct[pos],
            yerr=[np.maximum(pct[pos] - np.maximum(lo[pos], floor), 0.0), np.maximum(hi[pos] - pct[pos], 0.0)],
            fmt=marker + "-", color=color, ms=3.8, mec="white", mew=0.45,
            lw=1.2, elinewidth=0.85, capsize=1.8, label=label, zorder=3.5,
        )
        ax.scatter(
            x[~pos], np.full((~pos).sum(), floor), marker=marker, s=17,
            facecolors="white", edgecolors=color, linewidths=0.9, zorder=4,
        )
        vals[f"hazard_{model}"] = h
    ax.set_yscale("log")
    ax.set_ylim(floor / 1.55, 420)
    ax.set_yticks([floor, 0.01, 0.1, 1, 10], ["0", "0.01", "0.1", "1", "10"])
    ax.minorticks_off()
    ax.set_xticks([1, 3, 5, 7, 10], ["1", "3", "5", "7", "10+"])
    ax.set_xlabel("Steps correct so far (dwell)")
    ax.set_ylabel("Next step wrong (%)")
    grid(ax)
    panel(ax, "i", "Escape hazard within 16 steps", fontsize=8.5)
    hs, ls_lbl = ax.get_legend_handles_labels()
    hs.append(Line2D([], [], ls="none", marker="s", mfc="white", mec=GRAY, ms=4.2))
    ls_lbl.append("0 escapes observed")
    ax.legend(hs, ls_lbl, loc="upper left", ncol=2, fontsize=7.0, handletextpad=0.35, columnspacing=0.8)

    # (j) Reentry probability after wrong run
    ax = fig.add_subplot(gs[2, 2:])
    x = np.arange(1, 13)
    r = ci["reentry"]["s3_final"]
    ax.fill_between(x, r["lo"], r["hi"], color=VERM, alpha=0.16, lw=0, zorder=1.5)
    ax.plot(x, r["pct"], "o-", color=VERM, ms=3.8, mec="white", mew=0.45, lw=1.45, label="Degraded (seed 3)", zorder=3.5)
    ax.plot(x, v["nulls"]["rate_matched"]["reentry"]["pct"], "--", color=GRAY, lw=1.1, label="Rate-matched null", zorder=2.5)
    ax.plot(x, v["nulls"]["per_puzzle"]["reentry"]["pct"], ":", color=INK, lw=1.2, label="Per-puzzle null", zorder=2.5)
    ax.set_xticks([1, 3, 6, 9, 12], ["1", "3", "6", "9", "12+"])
    ax.set_xlabel("Steps wrong so far")
    ax.set_ylabel("Next step correct (%)")
    grid(ax)
    panel(ax, "j", "Return to a correct answer", fontsize=8.5)
    ax.legend(loc="upper right", fontsize=7.1)

    _save(
        fig, "fig_trajectory_dwell", vals,
        [
            "data/mechanism/seed3_traj_20261016.npz",
            "data/mechanism/seed3_traj_20261016.json",
            "data/mechanism/visual_data.json",
            "data/derived/dwell_intervals.json",
        ],
    )


# =============================================================================
# FIGURE 10 (Appendix): Depth and breadth coverage (ZERO colorbar collision!)
# =============================================================================
def depth_coverage() -> None:
    d = read("mechanism/depth_breadth.json")
    r = d["runs"]["r_rf_s0"]
    fig = plt.figure(figsize=(6.75, 2.95), facecolor="white")

    # Explicit non-colliding horizontal axes geometry: (a) + cax + generous gap + (b) + (c)
    ax0 = fig.add_axes([0.068, 0.215, 0.215, 0.640])
    cax = fig.add_axes([0.292, 0.215, 0.015, 0.640])
    ax1 = fig.add_axes([0.440, 0.215, 0.228, 0.640])
    ax2 = fig.add_axes([0.752, 0.215, 0.232, 0.640])

    # (a) Exact thinning heatmap over (T, K)
    fail = np.asarray(r["fail"])
    cover = 100.0 * (1.0 - fail)
    mesh = ax0.pcolormesh(
        np.arange(1, 17), np.arange(1, 33), cover,
        shading="auto", edgecolors="face", linewidth=0.05,
        cmap=SEQ_CIVIDIS, vmin=0, vmax=100,
    )
    cs = ax0.contour(
        np.arange(1, 17), np.arange(1, 33), cover,
        levels=[50, 90, 99], colors=["white", INK, INK], linewidths=0.85,
    )
    # Place non-overlapping contour callouts cleanly with high-contrast white halos
    for lvl, xy, txt_xy in [
        (50, (2.0, 6.0), (5.5, 6.5)),
        (90, (3.2, 16.0), (7.8, 15.5)),
        (99, (4.3, 27.0), (10.4, 26.5)),
    ]:
        segs = cs.allsegs[[50, 90, 99].index(lvl)][0]
        pt = segs[np.argmin(np.abs(segs[:, 1] - xy[1]))]
        ax0.annotate(
            f"{lvl}%", pt, xytext=txt_xy, va="center", ha="center",
            fontsize=7.25, fontweight="bold", color=INK,
            path_effects=halo(2.2, "white"),
            arrowprops=dict(arrowstyle="-", color=INK, lw=0.75, shrinkA=1, shrinkB=0),
        )
    for sp in ("top", "right"):
        ax0.spines[sp].set_visible(True)
    ax0.set_xlabel("Depth T")
    ax0.set_ylabel("Chains K")
    ax0.set_xticks([1, 8, 16])
    ax0.set_yticks([1, 8, 16, 32])
    panel(ax0, "a", "Coverage · run 0", fontsize=8.5)
    cb = fig.colorbar(mesh, cax=cax)
    cb.ax.tick_params(labelsize=7.1)
    cb.set_ticks([0, 25, 50, 75, 100])
    cb.set_label("Any correct (%)", fontsize=7.4, labelpad=2)

    # (b) Effective depth identification
    pairs = r["pairs"]
    for i, (k, mk, col) in enumerate([(2, "o", NAVY), (4, "s", VERM), (8, "^", TEAL), (16, "D", SKY)]):
        mask = np.asarray(pairs["k"]) == k
        ax1.plot(np.asarray(pairs["t"])[mask], np.asarray(pairs["g"])[mask],
                 mk, color=col, ms=3.8, label=f"K={k}", mec="white", mew=0.45, zorder=3.5)
    ts = np.arange(3, 17)
    ax1.plot(ts, (ts - r["T0"]) / (16 - r["T0"]), color=INK, lw=1.0, label="Linear fit", zorder=2.5)
    ax1.set_xlabel("Depth T")
    ax1.set_ylabel("Identified time change g")
    ax1.set_xticks([4, 8, 12, 16])
    grid(ax1)
    panel(ax1, "b", "Effective depth · run 0", fontsize=8.5)
    ax1.legend(ncol=2, handlelength=0.9, columnspacing=0.6, loc="upper left", fontsize=7.0)

    # (c) Fixed chain-step budgets
    series = {}
    ramp = [SKY, TEAL, NAVY]
    for i, budget in enumerate([16, 32, 64]):
        rows = np.array([
            [d["runs"][f"r_rf_s{s}"]["frontier"][str(budget)]["coverage_pct"][str(t)] for t in [4, 8, 16]]
            for s in [0, 1, 2]
        ])
        band(ax2, [4, 8, 16], rows, ramp[i], ["o", "s", "^"][i], label=f"{budget} chain-steps", lw=1.45, ms=3.8)
        series[str(budget)] = rows.tolist()
    ax2.set_xscale("log", base=2)
    ax2.set_xticks([4, 8, 16], ["4", "8", "16"])
    ax2.minorticks_off()
    ax2.set_xlim(3.3, 19.5)
    ax2.set_xlabel("Depth T (fixed K×T)")
    ax2.set_ylabel("Any correct (%)")
    ax2.set_ylim(83, 101)
    ax2.set_yticks([85, 90, 95, 100])
    grid(ax2)
    panel(ax2, "c", "Fixed budget (n = 3)", fontsize=8.5)
    ax2.legend(loc="lower right", fontsize=7.1)

    _save(fig, "fig_depth_coverage", {"seed0_T0": r["T0"], "fixed_budget": series}, ["data/mechanism/depth_breadth.json"])


# =============================================================================
# FIGURE 11 (Appendix): Per-run readout effects & validation Q@8 from scratch
# =============================================================================
def readout_seeds() -> None:
    new = csv("audit_20261116/seed_metrics.csv")
    key = {"winner": "r_rf", "random": "r_rf_rand", "mean": "r_rf_mean_ck"}
    fig = plt.figure(figsize=(6.75, 3.00), facecolor="white")
    gs = fig.add_gridspec(
        1, 3, left=0.075, right=0.985, bottom=0.195, top=0.805,
        wspace=0.58, width_ratios=[0.92, 1.38, 1.12],
    )
    vals: dict = {}

    # (a) Paired slopegraph
    ax = fig.add_subplot(gs[0])
    for r, (_, color, marker, ls) in RULES.items():
        d = new[new.arm == key[r]].sort_values("seed")
        for _, row in d.iterrows():
            is_win = (r == "winner")
            ax.plot(
                [0, 1], [row.ro_fixed_chain0, row.ro_x2_chain0],
                color=color, lw=1.5 if is_win else 1.0, ls="-" if is_win else ls,
                alpha=0.95 if is_win else 0.72,
                marker=marker, ms=3.8, mec="white", mew=0.45, zorder=3.5 if is_win else 2.5,
            )
            if is_win:
                ax.text(-0.08, row.ro_fixed_chain0, f"run {int(row.seed)}", fontsize=7.1,
                        ha="right", va="center", color=NAVY if row.seed == 2 else MUTED,
                        fontweight="bold" if row.seed == 2 else "normal")
        vals[r] = {"fixed": d.ro_fixed_chain0.tolist(), "commit": d.ro_x2_chain0.tolist()}
    ax.set_xticks([0, 1], ["Fixed\n(step 16)", "Commit-x2"])
    ax.set_xlim(-0.56, 1.20)
    ax.set_ylim(50, 93)
    ax.set_ylabel("Chain-0 accuracy (%)")
    grid(ax)
    panel(ax, "a", "Paired readouts", fontsize=8.5)

    # (b) Change by run on symlog scale with explicit linear zone & dodged points
    ax = fig.add_subplot(gs[1])
    groups = []
    for r in ["winner", "random", "mean"]:
        d = new[new.arm == key[r]]
        groups.append((
            RULES[r][0] + "\n(from scratch)",
            (d.ro_x2_chain0 - d.ro_fixed_chain0).to_numpy(),
            RULES[r][1], RULES[r][2],
        ))
    prelim = oldarm("core4090_20261024", "r_rf")
    maze = oldarm("v5_M4", "mz_r8")
    groups.append(("Repeat runs", (prelim.readout_x2_chain0 - prelim.readout_fixed_chain0).to_numpy(), NAVY, "o"))
    groups.append(("Maze-Unique", (maze.readout_x2_chain0 - maze.readout_fixed_chain0).to_numpy(), EMERALD, "D"))

    # Shade symlog linear zone [-1, +1] explicitly
    ax.axvspan(-1, 1, color=MIST, alpha=0.55, lw=0, zorder=0)
    ax.axvline(0, color=GRAY, lw=0.8, zorder=1)
    for i in range(0, len(groups), 2):
        ax.axhspan(i - 0.46, i + 0.46, zorder=-2, color=BAND, lw=0)

    for i, (label, delta, color, marker) in enumerate(groups):
        order = np.argsort(delta)
        offsets = np.linspace(-0.22, 0.22, len(delta)) if len(delta) > 1 else np.array([0.0])
        ys_pts = np.zeros(len(delta))
        ys_pts[order] = i + offsets
        ax.scatter(delta, ys_pts, s=22, color=color, marker=marker, edgecolors="white", linewidths=0.45, zorder=3.5)
        vals[label] = delta.tolist()
        if i == 0:
            for idx, dv in enumerate(delta):
                if dv >= 5:
                    ax.annotate(f"+{dv:.2f}", (dv, ys_pts[idx]),
                                xytext=(-4, -10 if dv > 20 else 6), textcoords="offset points",
                                ha="right", fontsize=7.05, fontweight="bold", color=NAVY)
        if i == 4:
            top_idx = int(np.argmax(delta))
            ax.annotate(f"+{delta[top_idx]:.1f}", (delta[top_idx], ys_pts[top_idx]),
                        xytext=(4, 0), textcoords="offset points",
                        ha="left", va="center", fontsize=7.05, fontweight="bold", color=EMERALD)

    ax.text(0.0, 4.42, "linear (±1)", ha="center", va="bottom", fontsize=7.0, color=MUTED, style="italic")
    ax.set_xscale("symlog", linthresh=1)
    ax.set_xlim(-4.2, 55)
    ax.set_xticks([-2, 0, 1, 10, 30], ["\u22122", "0", "1", "10", "30"])
    ax.minorticks_off()
    ax.set_yticks(range(len(groups)), [g[0] for g in groups])
    ax.invert_yaxis()
    ax.set_ylim(len(groups) - 0.45, -0.52)
    grid(ax, "x")
    ax.set_xlabel("Commit-x2 − fixed (pp)")
    panel(ax, "b", "Change by run", fontsize=8.5)

    # (c) Validation Q@8 from scratch
    val = csv("derived/fromscratch_validation.csv")
    ax = fig.add_subplot(gs[2])
    for r, (_, color, marker, ls) in RULES.items():
        for s in range(3):
            d = val[(val.rule == r) & (val.seed == s)].sort_values("update")
            bold = (r == "winner" and s == 2)
            is_win = (r == "winner")
            ax.plot(
                d["update"] / 1000.0, d.q8,
                color=color, lw=1.7 if bold else (1.1 if is_win else 0.85),
                ls="-" if is_win else ls, alpha=1.0 if bold else (0.85 if is_win else 0.55),
                marker=marker, ms=2.8 if bold else 2.0, mec="white", mew=0.35,
                zorder=4 if bold else 2.5,
            )
    w2q = val[(val.rule == "winner") & (val.seed == 2)].sort_values("update")
    ax.annotate(
        f"run 2 final: {w2q.q8.iloc[-1]:.1f}%",
        xy=(w2q["update"].iloc[-1] / 1000.0, w2q.q8.iloc[-1]),
        xytext=(50.0, 108.5),
        ha="center", va="center", fontsize=7.1, fontweight="bold", color=NAVY,
        path_effects=halo(1.8),
        arrowprops=dict(arrowstyle="-|>", color=NAVY, lw=0.8, connectionstyle="arc3,rad=-0.15", shrinkA=1, shrinkB=3),
        zorder=5,
    )
    ax.set_xlim(-2, 68)
    ax.set_xticks([0, 20, 40, 60])
    ax.set_ylim(0, 114)
    ax.set_yticks([0, 25, 50, 75, 100])
    ax.set_xlabel("Updates (thousands)")
    ax.set_ylabel("Validation Q@8 (%)", labelpad=1.5)
    grid(ax)
    panel(ax, "c", "Selection from scratch", fontsize=8.5)

    fig.legend(
        handles=rule_handles(include_oracle_styles=False),
        loc="upper center", ncol=3, bbox_to_anchor=(0.53, 0.992), columnspacing=1.5, fontsize=7.8,
    )
    _save(
        fig, "fig_readout_seeds", vals,
        [
            "data/audit_20261116/seed_metrics.csv",
            "data/audit_20261108/seed_metrics.csv",
            "data/derived/fromscratch_validation.csv",
        ],
    )


def main() -> None:
    funcs = [
        competition, readout_dynamics, cross_task,
        training_exposure, parameter_slices, trajectory_dwell, depth_coverage, readout_seeds,
    ]
    selected = sys.argv[1:]
    for fn in funcs:
        if not selected or fn.__name__ in selected:
            fn()
            print(fn.__name__ + " rendered cleanly", flush=True)
    target = PAPER / "evidence/data_figure_receipts.json"
    target.parent.mkdir(exist_ok=True)
    prior = json.loads(target.read_text(encoding="utf-8")) if target.exists() else {}
    prior.update(RECEIPTS)
    target.write_text(json.dumps(prior, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
