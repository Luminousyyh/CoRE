"""Render Figure 2: CoRe training gradient routing above a measured three-chain inference trace.

All readout scores and Sudoku board cells in panel (b) come directly from
paper/data/mechanism/seed3_traj_20261016.npz (puzzle 0, chains 0-2). Panel (a) is schematic.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import numpy as np
from matplotlib.patches import FancyArrowPatch, Rectangle, Circle, FancyBboxPatch
from matplotlib.path import Path as MplPath
from matplotlib.patches import PathPatch

from style import (
    NAVY, VERM, EMERALD, TEAL, INK, MUTED, GRAY, LIGHT, BAND, MIST, PALE_OK,
    PANEL_BG, PAPER, OUT, apply_style, save_figure, plt,
)

apply_style("CoRe.method")
TRACE = PAPER / "data/mechanism/seed3_traj_20261016.npz"
W, H = 486, 286  # 6.75 x 3.97 in at exact 72 pt/in


def main() -> None:
    OUT.mkdir(exist_ok=True)
    data = np.load(TRACE, allow_pickle=False)
    ids = np.arange(3)
    q = data["s3_final_p0_q"][:, ids].astype(float)
    preds = data["s3_final_p0_pred"][:, ids]
    positive = q > 0
    T, K = q.shape
    times = np.array([
        next((i for i in range(1, T) if positive[i - 1:i + 1, j].all()), T - 1)
        for j in range(K)
    ])
    scores = q[times, ids]
    chosen = int(np.argmax(scores))
    output = preds[times[chosen], chosen]
    clues = data["puz0_inputs"].reshape(9, 9)
    assert T == 16 and np.array_equal(times + 1, [3, 3, 2]) and chosen == 1
    assert np.array_equal(output.reshape(9, 9), data["puz0_labels"].reshape(9, 9))

    fig = plt.figure(figsize=(W / 72, H / 72), facecolor="white")
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, W), ylim=(H, 0))
    ax.set_axis_off()

    def label(x, y, s, size=8.3, color=INK, bold=False, align="center", **kw):
        return ax.text(
            x, y, s, size=size, ha=align, va="center", color=color,
            fontweight="bold" if bold else "normal", zorder=8, **kw,
        )

    def line(xs, ys, color=LIGHT, width=0.8, style="-", zorder=2):
        ax.plot(xs, ys, color=color, lw=width, ls=style, zorder=zorder)

    def arrow(x, y, xx, yy, color=INK, width=0.95, style="-", scale=7.5, rad=0.0, zorder=4):
        ax.add_patch(FancyArrowPatch(
            (x, y), (xx, yy), arrowstyle="-|>", color=color, lw=width,
            mutation_scale=scale, linestyle=style, shrinkA=0, shrinkB=0,
            connectionstyle=f"arc3,rad={rad}", zorder=zorder,
        ))

    def dot(x, y, radius, fill, stroke="none", lw=0.65, zorder=5):
        ax.add_patch(Circle((x, y), radius, facecolor=fill, edgecolor=stroke, lw=lw, zorder=zorder))

    def card(x, y, w, h, fill=PANEL_BG, edge=LIGHT, lw=0.7, radius=4.0, zorder=1):
        ax.add_patch(FancyBboxPatch(
            (x, y), w, h, boxstyle=f"round,pad=0,rounding_size={radius}",
            edgecolor=edge, facecolor=fill, linewidth=lw, zorder=zorder,
        ))

    def board(x, y, prediction=None, unit=8.0):
        for r in range(9):
            for c in range(9):
                fixed = clues[r, c] > 1
                val = clues[r, c] if fixed else (prediction[r, c] if prediction is not None else 0)
                xx, yy = x + unit * c, y + unit * r
                fill = MIST if fixed else ("white" if prediction is None else PALE_OK)
                ax.add_patch(Rectangle((xx, yy), unit, unit, facecolor=fill, edgecolor="none", zorder=2))
                if val:
                    label(
                        xx + unit / 2, yy + unit / 2 + 0.15, str(int(val) - 1),
                        7.15, INK if fixed else EMERALD, fixed,
                    )
        for k in range(10):
            xx, yy = x + unit * k, y + unit * k
            col, lw = (INK, 0.85) if k % 3 == 0 else ("#94A3B8", 0.28)
            line([xx, xx], [y, y + 9 * unit], col, lw, zorder=3)
            line([x, x + 9 * unit], [yy, yy], col, lw, zorder=3)

    # =========================================================================
    # PANEL (a): TRAINING — Select-and-Replay + Detached Q Head + Refill
    # =========================================================================
    label(4, 10, "(a)  Training: Select-and-Replay with Refill", 9.6, INK, True, "left")
    label(482, 10, r"Shared network $f_\theta$  ·  independent perturbations $P_W(z,\xi_k)$", 8.0, MUTED, False, "right")
    line([4, 482], [19, 19], LIGHT, 0.65)

    # Four structured stage backdrops
    card(4, 24, 82, 99, PANEL_BG, LIGHT, 0.6)
    card(96, 24, 118, 99, PANEL_BG, LIGHT, 0.6)
    card(226, 24, 86, 99, PANEL_BG, LIGHT, 0.6)
    card(324, 24, 158, 99, PANEL_BG, LIGHT, 0.6)

    # Stage headers
    label(45, 33, "1. Input & carry", 8.2, INK, True)
    label(155, 33, "2. Explore (no gradients)", 8.2, INK, True)
    label(269, 33, "3. Select winner", 8.2, INK, True)
    label(403, 33, r"4. Replay winner $J$", 8.2, INK, True)

    # Stage 1: Input puzzle + (z_H, z_L) badge
    board(9, 41, unit=7.8)
    label(45, 117, r"State $(z_H, z_L)$", 7.4, MUTED)

    # Connector 1 -> 2
    arrow(86, 76, 96, 76, INK, 1.0)

    # Stage 2: Smooth Bézier fan-out of K_tr stochastic trajectories
    x0, y0 = 104, 76
    dot(x0, y0, 3.2, VERM, "white", 0.5, zorder=6)
    branch_specs = [
        (53, r"$\xi_1$", r"$\ell_1$", GRAY, False),
        (76, r"$\xi_J$", r"$\ell_J$", NAVY, True),
        (101, r"$\xi_{K_{\mathrm{tr}}}$", r"$\ell_{K_{\mathrm{tr}}}$", GRAY, False),
    ]
    for yb, xi_lbl, loss_lbl, col, is_win in branch_specs:
        verts = [(x0, y0), (132, y0), (150, yb), (186, yb)]
        codes = [MplPath.MOVETO, MplPath.CURVE4, MplPath.CURVE4, MplPath.CURVE4]
        patch = PathPatch(
            MplPath(verts, codes), facecolor="none", edgecolor=col,
            lw=1.75 if is_win else 0.95, ls="-" if is_win else "--", zorder=3,
        )
        ax.add_patch(patch)
        # Step markers placed exactly on the cubic Bézier curve
        p0, p1, p2, p3 = [np.array(v, float) for v in verts]
        for tau in (0.42, 0.72):
            pt = ((1 - tau) ** 3 * p0 + 3 * (1 - tau) ** 2 * tau * p1
                  + 3 * (1 - tau) * tau ** 2 * p2 + tau ** 3 * p3)
            dot(pt[0], pt[1], 1.9 if is_win else 1.5, col, "white", 0.4, zorder=5)
        dot(186, yb, 3.8, col if is_win else "white", col, 1.15, zorder=6)
        label(201, yb, loss_lbl, 8.8, col, is_win)
        # Perturbation label cleanly positioned
        if yb < y0:
            label(144, 48, xi_lbl, 8.2, col)
        elif yb == y0:
            label(155, 67, xi_lbl, 8.4, col, True)
        else:
            label(144, 108, xi_lbl, 8.2, col)
    label(166, 89, r"$\vdots$", 8.5, GRAY)
    label(155, 117, r"Cache noise $\{\xi_k\}$", 7.35, MUTED)

    # Connector 2 -> 3
    arrow(214, 76, 226, 76, NAVY, 1.1)

    # Stage 3: Selection box + Labels y
    card(233, 60, 72, 34, MIST, NAVY, 0.85, radius=3.5, zorder=2)
    label(269, 72, r"$J=\arg\min_k\,\ell_k$", 8.4, NAVY, True)
    label(269, 85, "Lowest task loss", 7.35, NAVY)
    label(269, 44, r"Labels $y$", 8.0, VERM, True)
    arrow(269, 50, 269, 59, VERM, 1.0)
    label(269, 111, "Train only", 7.35, MUTED)

    # Connector 3 -> 4
    arrow(312, 76, 326, 76, NAVY, 1.15)
    label(318, 67, r"$J$", 8.4, NAVY, True)

    # Stage 4: Exact replay of winner J (Cycles 1, 2 detached; Cycle 3 differentiated)
    label(403, 45, r"Reuse incoming carry, $\xi_J$, and $\theta$", 7.65, NAVY)
    cx = [332, 383, 434]
    for idx, x in enumerate(cx):
        hot = idx == 2
        card(x, 57, 42, 28, NAVY if hot else "white", NAVY if hot else LIGHT, 0.9 if hot else 0.75, radius=3.0, zorder=2)
        label(x + 21, 68, f"Cycle {idx + 1}", 7.9, "white" if hot else INK, True)
        label(x + 21, 79, r"$\nabla_\theta$" if hot else "detached", 7.15, "#DCEEF7" if hot else MUTED)
        if idx < 2:
            arrow(x + 42.5, 71, x + 50.5, 71, GRAY, 0.85, scale=6.5)

    # Detached bracket & gradient return arrow
    line([334, 334, 423, 423], [89, 93, 93, 89], GRAY, 0.75)
    label(378.5, 102, "Detached prefix", 7.45, MUTED)
    arrow(474, 96, 436, 96, VERM, 1.25, scale=8.0)
    label(455, 106, "Task gradient", 7.6, VERM, True)

    # Integrated bottom status bar for Correctness Head & Slot Refill
    card(4, 129, 478, 22, MIST, LIGHT, 0.65, radius=3.0, zorder=1)
    label(12, 140, r"Correctness head $q$", 7.8, NAVY, True, "left")
    label(93, 140, r"Detached states from all $K_{\mathrm{tr}}$ chains $\rightarrow$ binary BCE", 7.65, INK, False, "left")
    line([276, 276], [133, 147], LIGHT, 0.8)
    label(284, 140, "Slot refill", 7.8, NAVY, True, "left")
    label(327, 140, r"Reset slot if $q_J>0$ (veto $\varepsilon=0.1$) or at $H$", 7.65, INK, False, "left")

    # =========================================================================
    # PANEL (b): INFERENCE — Recorded 3-chain readout on validation puzzle 0
    # =========================================================================
    label(4, 166, "(b)  Inference: Independent Commit-x2 Readout (Measured Puzzle 0)", 9.6, INK, True, "left")
    label(482, 166, "Label-free selection by highest logit at read", 8.0, MUTED, False, "right")
    line([4, 482], [175, 175], LIGHT, 0.65)

    label(16, 186, "Chain", 8.0, INK, True)
    label(158, 186, r"Supervision step (all $H = 16$ steps computed)", 8.0, INK, True)
    label(334, 186, "Score at read", 8.0, INK, True)
    label(445, 186, "Selected board", 8.0, INK, True)

    xs = np.linspace(44, 274, T)
    for t, x in enumerate(xs):
        label(x, 198, str(t + 1), 7.2, MUTED)

    row_ys = [213, 232, 251]
    for j in range(K):
        y = row_ys[j]
        hot = j == chosen
        if hot:
            card(4, y - 8.5, 362, 17, PALE_OK, EMERALD, 0.75, radius=3.0, zorder=1)
        elif j % 2 == 0:
            card(4, y - 8.0, 362, 16, BAND, "none", 0, radius=2.5, zorder=0.8)

        label(16, y, str(j), 8.6, EMERALD if hot else INK, True)
        line([xs[0], xs[-1]], [y, y], LIGHT, 0.85, zorder=2)

        # Highlight the consecutive positive commit pair (times[j]-1, times[j])
        if times[j] >= 1 and positive[times[j] - 1, j] and positive[times[j], j]:
            x_prev, x_cur = xs[times[j] - 1], xs[times[j]]
            line([x_prev, x_cur], [y, y], EMERALD if hot else NAVY, 2.2, zorder=3.5)

        for i, x in enumerate(xs):
            is_pos = bool(positive[i, j])
            fill = NAVY if is_pos else "white"
            stroke = NAVY if is_pos else GRAY
            dot(x, y, 2.6, fill, stroke, 0.85, zorder=5)
            if times[j] == i:
                dot(x, y, 5.2, "none", EMERALD if hot else INK, 1.35, zorder=6)

        arrow(284, y, 304, y, EMERALD if hot else GRAY, 0.85 if hot else 0.7, scale=6.5)
        label(334, y, f"{scores[j]:.2f}", 9.2 if hot else 8.4, EMERALD if hot else INK, hot)

    # Max selector arrow to board
    arrow(368, row_ys[chosen], 404, row_ys[chosen], EMERALD, 1.4, scale=8.5)
    label(386, row_ys[chosen] - 9, "Max.", 8.0, EMERALD, True)

    # Enlarged, crisp Sudoku board (72x72 pt)
    board(408, 195, output.reshape(9, 9), unit=8.1)

    # Clean bottom legend for Panel (b)
    ly = 274
    dot(10, ly, 2.6, NAVY, NAVY, 0.8)
    label(18, ly, r"$q>0$", 7.8, INK, False, "left")
    dot(58, ly, 2.6, "white", GRAY, 0.85)
    label(66, ly, r"$q\leq 0$", 7.8, INK, False, "left")
    dot(110, ly, 4.7, "none", INK, 1.2)
    label(120, ly, r"Commit-x2 read step (second consecutive $q>0$, or $H=16$)", 7.8, INK, False, "left")

    save_figure(
        fig,
        "fig_method",
        {
            "example": "s3_final_p0",
            "chain_ids": ids.tolist(),
            "read_steps": (times + 1).tolist(),
            "scores": scores.tolist(),
            "selected_chain": chosen,
        },
        ["data/mechanism/seed3_traj_20261016.npz"],
        formats=("pdf", "png", "svg"),
    )

    report = dict(
        example="s3_final_p0",
        chain_ids=ids.tolist(),
        read_steps=(times + 1).tolist(),
        scores=scores.tolist(),
        selected_chain=chosen,
        positive=positive.tolist(),
    )
    (PAPER / "evidence").mkdir(exist_ok=True)
    (PAPER / "evidence/method.json").write_text(json.dumps(report, indent=2), encoding="utf8")
    print(f"fig_method rendered cleanly (selected chain {chosen} at step {times[chosen] + 1}).")


if __name__ == "__main__":
    main()
