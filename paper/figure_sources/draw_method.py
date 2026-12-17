"""Schematic gradient routing above a measured three-chain example.

Run python paper/figure_sources/draw_method.py. All plotted readout scores and
board cells come from the public puzzle-0 trace. The top paths are schematic.
"""
from pathlib import Path
import json

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Rectangle, Circle, FancyBboxPatch
import numpy as np

PAPER = Path(__file__).resolve().parents[1]
OUT = PAPER / "figures"
TRACE = PAPER / "data/mechanism/seed3_traj_20261016.npz"
W, H = 486, 269  # 6.75 inches in the full-width figure environment
INK, BLUE, MID, GRAY = "#102A43", "#114C83", "#3479AE", "#536E85"
MIST, LINE, CLOUD = "#DEEAF3", "#A3BDCE", "#F1F7FB"
TEAL, PALE, ORANGE = "#087B61", "#E1F3EC", "#BC571B"
plt.rcParams.update({
    "font.family": "serif", "font.serif": ["Times New Roman", "STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix", "pdf.fonttype": 42, "svg.fonttype": "none",
    "svg.hashsalt": "CoRe.method", "lines.solid_capstyle": "round",
})


def main():
    OUT.mkdir(exist_ok=True)
    data = np.load(TRACE, allow_pickle=False)
    # Chain IDs are fixed in advance. Derive times and select on logits alone.
    ids = np.arange(3)
    q = data["s3_final_p0_q"][:, ids].astype(float)
    preds = data["s3_final_p0_pred"][:, ids]
    positive = q > 0
    T, K = q.shape
    times = np.array([next((i for i in range(1, T) if positive[i-1:i+1, j].all()), T-1)
                      for j in range(K)])
    scores = q[times, ids]
    chosen = int(np.argmax(scores))
    output = preds[times[chosen], chosen]
    clues = data["puz0_inputs"].reshape(9, 9)
    assert T == 16 and np.array_equal(times+1, [3, 3, 2]) and chosen == 1
    assert np.array_equal(output.reshape(9, 9), data["puz0_labels"].reshape(9, 9))

    fig = plt.figure(figsize=(W / 72, H / 72), facecolor="white")
    ax = fig.add_axes([0, 0, 1, 1], xlim=(0, W), ylim=(H, 0))
    ax.set_axis_off()

    def label(x, y, s, size=8.35, color=INK, bold=False, align="center", **kw):
        return ax.text(x, y, s, size=size, ha=align, va="center", color=color,
                       fontweight="bold" if bold else "normal", zorder=8, **kw)

    def line(xs, ys, color=LINE, width=.75, style="-", zorder=2):
        ax.plot(xs, ys, color=color, lw=width, ls=style, zorder=zorder)

    def arrow(x, y, xx, yy, color=INK, width=.95, style="-", scale=7):
        ax.add_patch(FancyArrowPatch((x, y), (xx, yy), arrowstyle="-|>", color=color, lw=width,
                                    mutation_scale=scale, linestyle=style, shrinkA=0, shrinkB=0,
                                    zorder=4))

    def dot(x, y, radius, fill, stroke="none", lw=.6):
        ax.add_patch(Circle((x, y), radius, facecolor=fill, edgecolor=stroke, lw=lw, zorder=5))

    def box(x, y, w, h, fill, edge="none", radius=2.5):
        ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle=f"round,pad=0,rounding_size={radius}",
                                   edgecolor=edge, facecolor=fill, linewidth=.66, zorder=1))

    def board(x, y, prediction=None):
        unit = 7.8
        for r in range(9):
            for c in range(9):
                fixed = clues[r, c] > 1
                val = clues[r, c] if fixed else (prediction[r, c] if prediction is not None else 0)
                xx, yy = x + unit*c, y + unit*r
                fill = MIST if fixed else ("white" if prediction is None else "#F1F9F6")
                ax.add_patch(Rectangle((xx, yy), unit, unit, facecolor=fill, edgecolor="none"))
                if val:
                    label(xx+unit/2, yy+unit/2+.15, str(int(val)-1), 7.05, INK if fixed else TEAL, fixed)
        for k in range(10):
            xx, yy = x+unit*k, y+unit*k
            color, lw = (INK, .74) if k % 3 == 0 else (LINE, .28)
            line([xx, xx], [y, y+9*unit], color, lw)
            line([x, x+9*unit], [yy, yy], color, lw)

    # Training. Position along a drawn branch is illustrative, not a PCA value.
    label(2, 8, "(a)   Training", 10.6, bold=True, align="left")
    label(483, 8, "One shared model  ·  independent perturbations", 8.6, GRAY, align="right")
    line([2, 484], [17, 17], LINE, .55)
    label(40, 29, "Input puzzle", 9.1, INK, True)
    board(5, 40)
    label(149, 29, "Explore without gradients", 9.1, INK, True)
    label(266, 29, "Select by task loss", 9.1, INK, True)
    label(405, 29, "Replay the winner", 9.1, INK, True)
    arrow(79, 75, 93, 75)
    xx = [96, 107, 120, 133, 144, 155, 169, 181, 195]
    tracks = [
        ([75, 72, 62, 64, 56, 48, 53, 45, 45], r"$\ell_1$", GRAY),
        ([75, 74, 77, 71, 76, 68, 70, 77, 75], r"$\ell_J$", BLUE),
        ([75, 81, 88, 85, 92, 98, 95, 105, 103], r"$\ell_K$", GRAY),
    ]
    for n, (yy, name, col) in enumerate(tracks):
        hot = n == 1
        line(xx, yy, col, 1.45 if hot else .86, "-" if hot else (0, (2, 1.6)))
        for x, y in zip(xx[1:], yy[1:]):
            dot(x, y, 2 if hot else 1.55, col, "white", .4)
        dot(xx[-1], yy[-1], 4.2, col if hot else "white", col, 1.1)
        label(209, yy[-1], name, 10, col)
        arrow(218, yy[-1], 230, 75 if hot else (60 if n == 0 else 90), col, .78)
    dot(96, 75, 3.25, ORANGE, "white", .45)
    label(121, 50, r"$\xi_1$", 9.4, GRAY)
    label(148, 65, r"$\xi_J$", 9.4, BLUE)
    label(128, 100, r"$\xi_K$", 9.4, GRAY)
    label(165, 84, r"$\vdots$", 8.6, GRAY)
    box(233, 55, 67, 40, CLOUD, LINE)
    label(266.5, 69, r"$J=\mathrm{argmin}_k\ \ell_k$", 9.1, BLUE)
    label(266.5, 83, "Winner index", 8.0, BLUE, True)
    label(266.5, 41, r"Labels $y$", 8.2, ORANGE)
    arrow(266.5, 47, 266.5, 54, ORANGE, .95)
    label(315, 67, r"$J$", 9, BLUE)
    arrow(301, 75, 329, 75, BLUE, 1.15)
    label(406, 45, r"Same incoming state, $\xi_J$ and $\theta$", 8.3, BLUE)
    for n, x in enumerate([331, 384, 437]):
        hot = n == 2
        box(x, 62, 42, 26, BLUE if hot else CLOUD, BLUE if hot else LINE)
        label(x+21, 75, f"Cycle {n+1}", 8.25, "white" if hot else INK, hot)
        if not hot:
            arrow(x+42.5, 75, x+52, 75, GRAY)
    label(378, 101, "Detached prefix", 8.15, GRAY)
    line([333, 333, 424, 424], [91, 94, 94, 91], LINE)
    arrow(477, 95, 439, 95, ORANGE, 1.05)
    label(458, 104, "Task gradient", 7.65, ORANGE, True)
    box(2, 118, 482, 21, CLOUD)
    label(9, 128.5, "All chains", 8.4, BLUE, True, "left")
    label(54, 128.5, r"Detached states  $\rightarrow$  correctness head $q$", 8.05, INK, False, "left")
    line([211, 211], [122, 135])
    label(221, 128.5, "Refill", 8.4, BLUE, True, "left")
    label(249, 128.5, r"Reset all chains on halt ($q_J>0$, subject to exploration) or at $H$.", 7.95, INK, False, "left")

    # Inference. Retain every measured sign, including after the read step.
    label(2, 153, "(b)   Inference", 10.6, bold=True, align="left")
    label(483, 153, "Read each chain, then select by its score", 8.6, GRAY, align="right")
    line([2, 484], [162, 162], LINE, .55)
    label(6, 174, "Chain", 8.2, INK, True, "left")
    label(159, 174, "Supervision step", 8.8, INK, True)
    label(337, 174, "Logit at read", 8.8, INK, True)
    label(445, 174, "Chosen board", 8.8, INK, True)
    xs = np.linspace(49, 284, T)
    for t, x in enumerate(xs):
        label(x, 186, str(t+1), 7.1, GRAY)
    for j in range(K):
        y = 200 + j*18
        hot = j == chosen
        if hot:
            box(3, y-8, 372, 16, PALE)
        label(17, y, str(j), 8.9, TEAL if hot else INK, True)
        line([xs[0], xs[-1]], [y, y], LINE, .73)
        for i, x in enumerate(xs):
            dot(x, y, 2.55, BLUE if positive[i, j] else "white", BLUE if positive[i, j] else GRAY, .83)
            if times[j] == i:
                dot(x, y, 5.1, "none", TEAL if hot else INK, 1.17)
        arrow(293, y, 307, y, GRAY, .69)
        label(337, y, f"{scores[j]:.2f}", 9.7 if hot else 8.9, TEAL if hot else INK, hot)
    arrow(365, 218, 404, 218, TEAL, 1.2)
    label(386, 209, "Max.", 8.1, TEAL, True)
    board(410, 183, output.reshape(9, 9))
    dot(10, 256, 2.55, BLUE, BLUE)
    label(18, 256, r"$q>0$", 8.2, INK, False, "left")
    dot(61, 256, 2.55, "white", GRAY, .83)
    label(69, 256, r"$q\leq0$", 8.2, INK, False, "left")
    dot(112, 256, 4.45, "none", INK, .96)
    label(123, 256, r"Read at the second consecutive positive score, or at $H=16$.", 8.25, INK, False, "left")
    fig.canvas.draw()
    for t in ax.texts:
        bbox = t.get_window_extent()
        if not fig.bbox.contains(*bbox.min) or not fig.bbox.contains(*bbox.max):
            raise ValueError(f"Text outside figure: {t.get_text()}")
    for ext in ("pdf", "png", "svg"):
        fig.savefig(OUT / f"fig_method.{ext}", dpi=300)
    plt.close(fig)
    report = dict(example="s3_final_p0", chain_ids=ids.tolist(), read_steps=(times+1).tolist(),
                  scores=scores.tolist(), selected_chain=chosen, positive=positive.tolist())
    (PAPER / "evidence").mkdir(exist_ok=True)
    (PAPER / "evidence/method.json").write_text(json.dumps(report, indent=2), encoding="utf8")
    print("Selected chain", chosen, "at step", times[chosen]+1)


if __name__ == "__main__":
    main()

