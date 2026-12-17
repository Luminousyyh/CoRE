"""Shared ICML 2027 publication style system and QA utilities for all CoRe figures.

Design principles:
- Exact print physical width (6.75 in full-width, 3.25 in single-column) so 1 pt in
  Matplotlib equals 1 pt in the compiled ICML PDF.
- WCAG 2.2 AA contrast-audited colorblind-safe semantic palette with redundant marker
  shape and line-style encodings across every figure.
- Automated pre-export QA: minimum visible font >= 7.0 pt, English-only text, zero
  banned engineering terms (check_wording.py), and figure-bounds clipping check.
"""
from __future__ import annotations

import hashlib
import sys
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patheffects as pe
from matplotlib.colors import LinearSegmentedColormap
from matplotlib.lines import Line2D

HERE = Path(__file__).resolve().parent
PAPER = HERE.parent
DATA = PAPER / "data"
OUT = PAPER / "figures"

sys.path.insert(0, str(PAPER / "scripts"))
from check_wording import PATTERN as ENGINEERING  # noqa: E402

# WCAG-audited colorblind-safe semantic palette (all primary colors >= 4.2:1 on #FFFFFF)
NAVY = "#0B4F8A"       # Primary CoRe / Winner replay (contrast 8.40)
BLUE = NAVY
VERM = "#C84B11"       # Degraded / Wrong / Random chain / Oracle ref (contrast 4.70)
ORANGE = VERM
TEAL = "#0F8B74"       # Mean loss / Secondary positive series (contrast 4.23)
EMERALD = "#0B7A5C"    # Correct / Retained / Gain (contrast 5.31)
GREEN = EMERALD
SKY = "#3B82B6"        # Secondary accent / Healthy seed 4
GOLD = "#B45309"       # High-contrast marker accent on dark contours

INK = "#0F172A"        # Primary text & strong lines (contrast 17.85)
MUTED = "#475569"      # Secondary text & tick labels (contrast 7.58)
GRAY = "#64748B"       # Background runs / neutral controls
LIGHT = "#CBD5E1"      # Connectors / subtle borders
GRID = "#E5EBF1"       # Subtle background gridlines
BAND = "#F4F7FA"       # Alternating table/plot stripes
MIST = "#E8F1F8"       # Soft blue tint / Sudoku clues
PALE_OK = "#E6F5F0"    # Soft emerald highlight / victory band
PALE_ERR = "#FCECE4"   # Soft vermillion error tint
PANEL_BG = "#F8FAFC"   # Subtle schematic card fill

# Fixed semantic encoding for training rules across all competition & readout figures
RULES = {
    "winner": ("Winner replay", NAVY, "o", "-"),
    "random": ("Random chain", VERM, "s", "--"),
    "mean": ("Mean loss", TEAL, "^", "-."),
}

# Perceptually monotonic ocean-slate sequential map (print-safe, crisp contour contrast)
SEQ_OCEAN = LinearSegmentedColormap.from_list(
    "core_ocean",
    ["#F8FBFD", "#DCEEF7", "#9CC8E2", "#4B8DC0", "#1A568C", "#092544"],
)
SEQ_CIVIDIS = plt.colormaps["cividis"]


def apply_style(hashsalt: str = "CoRe") -> None:
    """Configure Matplotlib defaults to match icml2027.sty Times/STIX typography."""
    plt.rcParams.update({
        "font.family": "serif",
        "font.serif": ["Times New Roman", "STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 8.4,
        "axes.titlesize": 9.0,
        "axes.titleweight": "bold",
        "axes.labelsize": 8.3,
        "xtick.labelsize": 7.7,
        "ytick.labelsize": 7.7,
        "legend.fontsize": 7.7,
        "axes.edgecolor": "#64748B",
        "axes.linewidth": 0.62,
        "grid.linewidth": 0.45,
        "grid.color": GRID,
        "grid.linestyle": "-",
        "text.color": INK,
        "axes.labelcolor": INK,
        "xtick.color": MUTED,
        "ytick.color": MUTED,
        "figure.facecolor": "white",
        "axes.facecolor": "white",
        "savefig.facecolor": "white",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "svg.fonttype": "none",
        "svg.hashsalt": hashsalt,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "xtick.major.size": 2.6,
        "ytick.major.size": 2.6,
        "xtick.major.width": 0.62,
        "ytick.major.width": 0.62,
        "lines.solid_capstyle": "round",
        "lines.solid_joinstyle": "round",
        "legend.frameon": False,
        "legend.handlelength": 1.8,
        "legend.handletextpad": 0.48,
        "legend.borderaxespad": 0.35,
        "legend.labelspacing": 0.32,
    })


def halo(lw: float = 2.2, color: str = "white") -> list:
    """White stroke halo so annotations remain crisp over lines and contours."""
    return [pe.withStroke(linewidth=lw, foreground=color), pe.Normal()]


def panel(ax, letter: str, title: str, pad: float = 6.5, fontsize: float = 9.0) -> None:
    """Consistent ICML panel title: bold (a) followed by clean title."""
    ax.set_title(
        f"({letter})  {title}",
        loc="left",
        pad=pad,
        fontsize=fontsize,
        color=INK,
        fontweight="bold",
    )


def grid(ax, axis: str = "y", ls: str = "-") -> None:
    ax.grid(axis=axis, linestyle=ls, color=GRID, linewidth=0.48)
    ax.set_axisbelow(True)


def log2k(ax, ks=(1, 2, 4, 8, 16, 32), left_factor: float = 1.28, right_factor: float = 1.28) -> None:
    ax.set_xscale("log", base=2)
    ax.set_xticks(ks, [str(k) for k in ks])
    ax.minorticks_off()
    ax.set_xlim(ks[0] / left_factor, ks[-1] * right_factor)


def band(
    ax,
    x,
    rows,
    color: str,
    marker: str | None,
    label: str | None = None,
    ls: str = "-",
    lw: float = 1.4,
    ms: float = 3.8,
    alpha: float = 0.14,
    mfc: str | None = None,
    zorder: float = 3,
):
    """Plot mean curve with +/- sample-SD ribbon (ddof=1, upper-clipped at 100)."""
    rows = np.atleast_2d(np.asarray(rows, float))
    y = rows.mean(0)
    if len(rows) > 1 and alpha > 0:
        sd = rows.std(0, ddof=1)
        ax.fill_between(
            x,
            y - sd,
            np.minimum(y + sd, 100.0),
            color=color,
            alpha=alpha,
            lw=0,
            zorder=zorder - 1,
        )
    ax.plot(
        x,
        y,
        ls=ls,
        color=color,
        lw=lw,
        marker=marker,
        ms=ms,
        mec="white" if mfc is None else color,
        mew=0.65,
        mfc=color if mfc is None else mfc,
        label=label,
        zorder=zorder,
    )
    return y


def rule_handles(include_oracle_styles: bool = True) -> list[Line2D]:
    hs = [
        Line2D(
            [], [], color=c, marker=m, ls=ls, ms=4.3, mec="white", mew=0.6, lw=1.4, label=name
        )
        for name, c, m, ls in RULES.values()
    ]
    if include_oracle_styles:
        hs += [
            Line2D([], [], color=GRAY, lw=1.35, ls="-", label="Q-selected"),
            Line2D([], [], color=GRAY, lw=1.15, ls=":", label="Any correct (oracle)"),
        ]
    return hs


def check_figure_qa(fig, stem: str, min_pt: float = 7.0, check_clip: bool = True) -> float:
    """Verify font size floor, language purity, engineering-wording ban, and canvas bounds."""
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    texts = [
        t for t in fig.findobj(matplotlib.text.Text)
        if t.get_visible() and t.get_text().strip()
    ]
    smallest = min(t.get_fontsize() for t in texts)
    assert smallest >= min_pt - 1e-8, f"{stem}: text smaller than {min_pt} pt ({smallest:.2f} pt)"
    assert not any(any("\u3400" <= c <= "\u9fff" for c in t.get_text()) for t in texts), (
        f"{stem}: non-English CJK character detected"
    )
    flagged = [t.get_text() for t in texts if ENGINEERING.search(t.get_text())]
    assert not flagged, f"{stem}: banned engineering wording: {flagged}"

    if check_clip:
        fb = fig.bbox
        margin = 1.5  # 1.5 px rendering tolerance
        for t in texts:
            bb = t.get_window_extent(renderer=renderer)
            if bb.width == 0 and bb.height == 0:
                continue
            if (
                bb.x0 < fb.x0 - margin
                or bb.y0 < fb.y0 - margin
                or bb.x1 > fb.x1 + margin
                or bb.y1 > fb.y1 + margin
            ):
                raise AssertionError(
                    f"{stem}: text clipped outside canvas: {t.get_text()!r} "
                    f"bbox=({bb.x0:.1f},{bb.y0:.1f},{bb.x1:.1f},{bb.y1:.1f}) vs fig=({fb.x0:.1f},{fb.y0:.1f},{fb.x1:.1f},{fb.y1:.1f})"
                )
    return float(smallest)


def save_figure(
    fig,
    stem: str,
    values: dict,
    sources: list[str],
    receipts: dict | None = None,
    formats: tuple[str, ...] = ("pdf", "png", "svg"),
    dpi: int = 300,
    check_clip: bool = True,
) -> dict:
    """Run automated QA, export deterministic vector/raster outputs, and record receipts."""
    OUT.mkdir(exist_ok=True)
    smallest = check_figure_qa(fig, stem, check_clip=check_clip)
    meta_map = {"pdf": {"CreationDate": None}, "svg": {"Date": None}, "png": {}}
    outputs = {}
    for ext in formats:
        path = OUT / f"{stem}.{ext}"
        kw = {"dpi": dpi} if ext == "png" else {}
        if meta_map.get(ext):
            kw["metadata"] = meta_map[ext]
        fig.savefig(path, **kw)
        outputs[ext] = hashlib.sha256(path.read_bytes()).hexdigest()
    receipt = {
        "size_inches": [round(float(v), 3) for v in fig.get_size_inches()],
        "minimum_visible_label_pt": round(smallest, 2),
        "language": "en",
        "white_background": True,
        "sources": sources,
        "plotted": values,
        "outputs": outputs,
    }
    if receipts is not None:
        receipts[stem] = receipt
    plt.close(fig)
    return receipt
