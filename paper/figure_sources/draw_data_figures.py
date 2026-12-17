#!/usr/bin/env python3
"""Deterministic, source-bound empirical figures for the CoRe manuscript; no model evaluation.

Every plotted value is read from data/ (audited tables, frozen mechanism exports, or the
derived files written by scripts/extract_figure_data.py). Figure text is limited to axes,
legends and panel titles; protocol details live in the LaTeX captions.
"""
from __future__ import annotations
import hashlib, json, sys
from pathlib import Path
import numpy as np
import pandas as pd
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle
from matplotlib.colors import LinearSegmentedColormap, LogNorm

HERE = Path(__file__).resolve().parent; PAPER = HERE.parent; DATA = PAPER / 'data'; OUT = PAPER / 'figures'
sys.path.insert(0, str(PAPER / 'scripts'))
from check_wording import PATTERN as ENGINEERING  # noqa: E402

# Set at the manuscript's full width (6.75 in). Native and printed point sizes match.
# A single identity for each rule, independent encodings for status and uncertainty.
BLUE, ORANGE, TEAL, SKY = '#10477D', '#C96422', '#148476', '#538FC3'
GREEN, VERM, GRAY, INK, MUTED, LIGHT, GRID = '#087B5C', '#CD5718', '#76889B', '#11283E', '#435C72', '#ABC3D7', '#D9E3EB'
RULES = {'winner': ('Winner replay', BLUE, 'o'), 'random': ('Random chain', ORANGE, 's'), 'mean': ('Mean loss', TEAL, '^')}
SEQ = LinearSegmentedColormap.from_list('depth', ['#F9FCFF', '#DCEFF7', '#A0CDE6', '#5699C9', '#215D95', '#0D2C54'])
plt.rcParams.update({
    'font.family': 'serif', 'font.serif': ['Times New Roman', 'STIXGeneral', 'DejaVu Serif'],
    'mathtext.fontset': 'stix', 'font.size': 8.25, 'axes.titlesize': 8.9,
    'axes.labelsize': 8.2, 'xtick.labelsize': 7.55, 'ytick.labelsize': 7.55,
    'legend.fontsize': 7.55, 'axes.edgecolor': '#8092A1', 'axes.linewidth': .58,
    'grid.linewidth': .43, 'grid.color': GRID, 'grid.linestyle': '-',
    'text.color': INK, 'axes.labelcolor': INK, 'xtick.color': MUTED, 'ytick.color': MUTED,
    'figure.facecolor': 'white', 'axes.facecolor': 'white', 'savefig.facecolor': 'white',
    'pdf.fonttype': 42, 'ps.fonttype': 42, 'svg.fonttype': 'none', 'svg.hashsalt': 'CoRe',
    'axes.spines.top': False, 'axes.spines.right': False, 'xtick.major.size': 2.3,
    'ytick.major.size': 2.3, 'xtick.major.width': .58, 'ytick.major.width': .58,
    'lines.solid_capstyle': 'round', 'legend.frameon': False, 'legend.handlelength': 1.6,
    'legend.handletextpad': .5, 'legend.borderaxespad': .32, 'legend.labelspacing': .32,
})
RECEIPTS = {}


def read(name): return json.loads((DATA / name).read_text(encoding='utf-8'))
def csv(name): return pd.read_csv(DATA / name)
def oldarm(cohort, spec):
    d = csv('audit_20261108/seed_metrics.csv'); return d[(d.cohort == cohort) & (d.spec.str.strip() == spec)].sort_values('seed')
def panel(ax, letter, title, pad=6):
    ax.set_title(f'({letter})  {title}', loc='left', pad=pad, color='#122D46', fontweight='bold')
def grid(ax, axis='y'): ax.grid(axis=axis); ax.set_axisbelow(True)
def log2k(ax, ks=(1, 2, 4, 8, 16, 32)):
    ax.set_xscale('log', base=2); ax.set_xticks(ks, [str(k) for k in ks]); ax.minorticks_off(); ax.set_xlim(ks[0] / 1.25, ks[-1] * 1.25)


def band(ax, x, rows, color, marker, label=None, ls='-', lw=1.3, ms=3.6, alpha=.16, mfc=None):
    """Mean line with a mean +/- sample-SD band over runs (rows); one row draws no band."""
    rows = np.atleast_2d(np.asarray(rows, float)); y = rows.mean(0)
    if len(rows) > 1:
        sd = rows.std(0, ddof=1); ax.fill_between(x, y - sd, np.minimum(y + sd, 100), color=color, alpha=alpha, lw=0)
    ax.plot(x, y, ls=ls, color=color, lw=lw, marker=marker, ms=ms, mec='white' if mfc is None else color,
            mew=.6, mfc=color if mfc is None else mfc, label=label, zorder=3)
    return y


def save(fig, stem, values, sources):
    OUT.mkdir(exist_ok=True)
    fig.canvas.draw()
    texts = [t for t in fig.findobj(matplotlib.text.Text) if t.get_visible() and t.get_text().strip()]
    smallest = min(t.get_fontsize() for t in texts)
    assert smallest >= 7 - 1e-8, (stem, smallest)
    assert not any(any('㐀' <= c <= '鿿' for c in t.get_text()) for t in texts), stem
    flagged = [t.get_text() for t in texts if ENGINEERING.search(t.get_text())]
    assert not flagged, (stem, flagged)
    for ext in ['pdf', 'png', 'svg']:
        fig.savefig(OUT / f'{stem}.{ext}', dpi=300)
    RECEIPTS[stem] = {'size_inches': [round(float(v), 3) for v in fig.get_size_inches()],
                      'minimum_visible_label_pt': smallest, 'language': 'en', 'white_background': True,
                      'sources': sources, 'plotted': values,
                      'outputs': {ext: hashlib.sha256((OUT / f'{stem}.{ext}').read_bytes()).hexdigest() for ext in ['pdf', 'png', 'svg']}}
    plt.close(fig)


def rule_handles(styles=True):
    hs = [Line2D([], [], color=c, marker=m, ms=4, mec='white', mew=.6, lw=1.3, label=n) for n, c, m in RULES.values()]
    if styles:
        hs += [Line2D([], [], color=GRAY, lw=1.2, label='Q-selected'), Line2D([], [], color=GRAY, lw=1.2, ls='--', label='Any correct (oracle)')]
    return hs


def competition():
    fig = plt.figure(figsize=(6.75, 2.78))
    gs = fig.add_gridspec(1, 4, left=.068, right=.99, bottom=.17, top=.76, wspace=.5, width_ratios=[1, 1, 1.12, 1.3])
    ax = fig.add_subplot(gs[0]); vals = {}
    arms = [('random', 'ft_rf_e0_rand'), ('mean', 'ft_rf_e0_mean_ck'), ('winner', 'ft_rf_e0')]
    ys = {r: oldarm('v6_M1a', s).k1_chain0.to_numpy() for r, s in arms}
    assert all(len(v) == 5 for v in ys.values())
    for p in range(5):
        ax.plot(range(3), [ys[r][p] for r, _ in arms], color=LIGHT, lw=.7, zorder=1)
    for i, (r, _) in enumerate(arms):
        name, color, marker = RULES[r]
        ax.scatter(np.full(5, i), ys[r], s=13, color=color, marker=marker, edgecolors='white', linewidths=.4, zorder=3)
        ax.plot([i - .22, i + .22], [ys[r].mean()] * 2, color=color, lw=1.8, zorder=4)
    d_r, d_m = (ys['winner'] - ys['random']).mean(), (ys['winner'] - ys['mean']).mean()
    ax.text(.045, .935, f'+{d_r:.1f} vs random\n+{d_m:.1f} vs mean', transform=ax.transAxes,
            ha='left', va='top', fontsize=7.45, color=BLUE, linespacing=1.2,
            bbox=dict(facecolor='white', edgecolor='none', pad=.5))
    ax.set_xticks(range(3), ['Random', 'Mean', 'Winner']); ax.set_xlim(-.4, 2.4); ax.set_ylim(25, 104)
    ax.set_ylabel('Test accuracy, K=1 (%)'); grid(ax); panel(ax, 'a', 'Matched fine-tuning')
    vals['fine_tuning'] = {r: ys[r].tolist() for r, _ in arms}
    new = csv('audit_20261116/seed_metrics.csv'); key = {'winner': 'r_rf', 'random': 'r_rf_rand', 'mean': 'r_rf_mean_ck'}
    ax = fig.add_subplot(gs[1], sharey=ax)
    for i, r in enumerate(['random', 'mean', 'winner']):
        d = new[new.arm == key[r]].sort_values('seed'); y = d.k1_chain0.to_numpy(); name, color, marker = RULES[r]
        ax.errorbar(i + .17, y.mean(), yerr=y.std(ddof=1), fmt='none', ecolor=color, elinewidth=1, capsize=2.5, zorder=2)
        ax.plot([i + .07, i + .27], [y.mean()] * 2, color=color, lw=1.8, zorder=3)
        ax.scatter(np.full(3, i - .1), y, s=15, color=color, marker=marker, edgecolors='white', linewidths=.4, zorder=4)
        for s, v in zip(d.seed, y):
            if r == 'winner':
                ax.text(i - .24, v, f'run {s}', ha='right', va='center', fontsize=7.3, color=MUTED)
        vals[f'from_scratch_{r}'] = y.tolist()
    ax.text(1, 29, 'Inconclusive', ha='center', va='bottom', fontsize=8, style='italic', color=MUTED)
    ax.set_xticks(range(3), ['Random', 'Mean', 'Winner']); ax.set_xlim(-.5, 2.45); grid(ax)
    plt.setp(ax.get_yticklabels(), visible=False); panel(ax, 'b', 'From scratch')
    pool = csv('derived/fromscratch_pool_scaling.csv'); ks = np.array([1, 2, 4, 8, 16, 32])
    ax = fig.add_subplot(gs[2])
    for r, (name, color, marker) in RULES.items():
        d = pool[pool.rule == r]
        q = d.pivot(index='seed', columns='K', values='q_select')[ks].to_numpy()
        a = d.pivot(index='seed', columns='K', values='any')[ks].to_numpy()
        band(ax, ks, q, color, marker)
        band(ax, ks, a, color, None, ls='--', lw=.9, alpha=0)
        vals[f'pool_{r}'] = {'q_select': q.tolist(), 'any': a.tolist()}
    log2k(ax); ax.set_ylim(40, 103); ax.set_xlabel('Evaluation chains K'); ax.set_ylabel('Test accuracy (%)', labelpad=1)
    grid(ax); panel(ax, 'c', 'Pool size')
    val = csv('derived/fromscratch_validation.csv'); ax = fig.add_subplot(gs[3])
    for r, (name, color, marker) in RULES.items():
        for s in range(3):
            d = val[(val.rule == r) & (val.seed == s)].sort_values('update')
            bold = r == 'winner' and s == 2
            ax.plot(d['update'] / 1000, d.chain0, color=color, lw=1.65 if bold else .9, alpha=1 if bold else .72,
                    marker=marker, ms=2.6 if bold else 2, mec='white', mew=.4, zorder=3 if bold else 2)
    w2 = val[(val.rule == 'winner') & (val.seed == 2)].set_index('update').chain0
    peak = w2.idxmax()
    ax.annotate(f'{w2[peak]:.1f}', (peak / 1000, w2[peak]), xytext=(-10, 7), textcoords='offset points', fontsize=7, color=BLUE)
    ax.annotate(f'{w2.iloc[-1]:.1f}', (w2.index[-1] / 1000, w2.iloc[-1]), xytext=(-4, -5), textcoords='offset points', ha='right', va='top', fontsize=7, color=BLUE)
    ax.set_xlim(-2, 69); ax.set_xticks([0, 20, 40, 60]); ax.set_ylim(0, 100); grid(ax)
    ax.set_xlabel('Updates (thousands)'); ax.set_ylabel('Validation, chain 0 (%)', labelpad=1)
    panel(ax, 'd', 'Training dynamics')
    vals['validation_winner_seed2'] = {'peak_update': int(peak), 'peak': float(w2[peak]), 'final': float(w2.iloc[-1])}
    fig.legend(handles=rule_handles(), loc='upper center', ncol=5, bbox_to_anchor=(.52, .99), columnspacing=1.4, handletextpad=.5)
    save(fig, 'fig_competition', vals, ['data/audit_20261108/seed_metrics.csv', 'data/audit_20261116/seed_metrics.csv',
                                        'data/derived/fromscratch_pool_scaling.csv', 'data/derived/fromscratch_validation.csv'])


def board(ax, pred, inputs, labels, title):
    pred = np.asarray(pred).reshape(9, 9); inputs = np.asarray(inputs).reshape(9, 9); labels = np.asarray(labels).reshape(9, 9)
    for r in range(9):
        for c in range(9):
            wrong = pred[r, c] != labels[r, c]; given = inputs[r, c] > 1
            ax.add_patch(Rectangle((c, r), 1, 1, facecolor='#FFE0C7' if wrong else ('#E4E9EC' if given else ('#EDF7F5' if np.array_equal(pred, labels) else 'white')), edgecolor='none'))
            ax.text(c + .5, r + .53, str(int(pred[r, c]) - 1), ha='center', va='center', fontsize=7,
                    fontweight='bold' if given else 'normal', color=VERM if wrong else (INK if given else BLUE))
    for j in range(10):
        lw = .82 if j % 3 == 0 else .24
        rule = INK if j % 3 == 0 else '#9AACBB'
        ax.plot([j, j], [0, 9], color=rule, lw=lw); ax.plot([0, 9], [j, j], color=rule, lw=lw)
    ax.set_xlim(0, 9); ax.set_ylim(9, 0); ax.set_aspect('equal'); ax.axis('off')
    ax.set_title(title, fontsize=7.85, pad=3.8, color=GREEN if np.array_equal(pred, labels) else INK,
                 fontweight='bold' if np.array_equal(pred, labels) else 'normal')


def readout_dynamics():
    z = np.load(DATA / 'mechanism/seed3_traj_20261016.npz'); p = 's3_final_p0_'
    coords, ok, q, err = z[p + 'coords'], z[p + 'ok'][:, 0], z[p + 'q'][:, 0], z[p + 'cell_err'][:, 0] * 100
    assert coords.shape == (17, 32, 2) and np.array_equal(np.flatnonzero(ok) + 1, np.arange(2, 7))
    commit = next(t + 1 for t in range(1, 16) if q[t - 1] > 0 and q[t] > 0)
    assert commit == 3
    fig = plt.figure(figsize=(6.75, 3.53))
    ax = fig.add_axes([.035, .19, .232, .72])
    for c in range(32):
        ax.plot(coords[:, c, 0], coords[:, c, 1], color=LIGHT, lw=.43, alpha=.45, zorder=1)
    ax.plot(coords[:, 0, 0], coords[:, 0, 1], color=INK, lw=1.18, zorder=3)
    ax.scatter(*coords[0, 0], marker='^', s=26, facecolor='white', edgecolor=INK, linewidth=.7, zorder=4)
    for t in range(16):
        good = bool(ok[t])
        ax.scatter(*coords[t + 1, 0], marker='o' if good else 's', s=19, color=GREEN if good else VERM, edgecolors='white', linewidths=.4, zorder=5)
    for t, off in [(1, (-10, -10)), (3, (6, 0)), (7, (5, 0)), (16, (4, -9))]:
        ax.annotate(str(t), coords[t, 0], xytext=off, textcoords='offset points', fontsize=7.6,
                    color=INK, weight='bold', bbox=dict(facecolor='white', edgecolor='none', alpha=.9, pad=.25), zorder=6)
    ax.set_xticks([]); ax.set_yticks([]); ax.set_xlabel('PC 1'); ax.set_ylabel('PC 2')
    ax.legend(handles=[Line2D([], [], ls='none', marker='o', color=GREEN, ms=4, label='Correct'),
                       Line2D([], [], ls='none', marker='s', color=VERM, ms=4, label='Wrong'),
                       Line2D([], [], ls='none', marker='^', mfc='white', mec=INK, ms=4, label='Start')],
              loc='upper center', bbox_to_anchor=(.53, -.11), ncol=3, columnspacing=.65, handletextpad=.1, handlelength=1, fontsize=7.25)
    ax.margins(.105); panel(ax, 'a', 'Latent trajectory', pad=7)
    roles = {1: 'Step 1\nInitial prediction', 3: 'Step 3\nCommit · correct', 7: 'Step 7\nFirst exit', 16: 'Step 16\nFixed depth'}
    for j, t in enumerate([1, 3, 7, 16]):
        bx = fig.add_axes([.325 + j * .169, .513, .151, .30])
        board(bx, z[p + 'pred'][t - 1, 0], z['puz0_inputs'], z['puz0_labels'], roles[t])
    fig.text(.325, .939, '(b)  One chain, four predictions', fontsize=8.9, fontweight='bold')
    steps = np.arange(1, 17)
    cx = fig.add_axes([.365, .304, .61, .113]); dx = fig.add_axes([.365, .109, .61, .113], sharex=cx)
    for a in (cx, dx):
        a.axvspan(1.5, 6.5, color=GREEN, alpha=.115, lw=0, zorder=0); grid(a)
    cx.axhline(0, color=GRAY, lw=.6, zorder=1)
    cx.plot(steps, q, color=INK, lw=.9, zorder=2)
    for t in range(16):
        good = bool(ok[t])
        cx.scatter(t + 1, q[t], marker='o' if good else 's', s=11, color=GREEN if good else VERM, edgecolors='white', linewidths=.3, zorder=3)
    cx.annotate('commit', (commit, q[commit - 1]), xytext=(0, -12), textcoords='offset points', ha='center', fontsize=7, color=INK)
    cx.annotate('first exit', (7, q[6]), xytext=(9, -1), textcoords='offset points', ha='left', va='center', fontsize=7, color=INK)
    cx.set_ylim(-10, 9); cx.set_yticks([-8, 0, 8]); cx.set_ylabel('q logit', labelpad=2)
    plt.setp(cx.get_xticklabels(), visible=False); panel(cx, 'c', 'Correctness logit', pad=3)
    dx.plot(steps, err, color=BLUE, lw=1.1, marker='o', ms=2.3, mfc=INK, mec='white', mew=.3)
    dx.set_ylim(-4, 64); dx.set_yticks([0, 30, 60]); dx.set_ylabel('Error (%)', labelpad=2)
    dx.set_xlim(.6, 16.4); dx.set_xticks([1, 3, 7, 16]); dx.set_xlabel('Supervision step', labelpad=1)
    panel(dx, 'd', 'Cell error', pad=3)
    save(fig, 'fig_readout_dynamics', {'puzzle': 0, 'chain': 0, 'correct_steps': (np.flatnonzero(ok) + 1).tolist(),
                                       'commit_step': commit, 'q': q.tolist(), 'cell_error_pct': err.tolist()},
         ['data/mechanism/seed3_traj_20261016.npz', 'data/mechanism/seed3_traj_20261016.json'])


def cross_task():
    fig = plt.figure(figsize=(6.75, 2.65))
    gs = fig.add_gridspec(1, 3, left=.07, right=.985, bottom=.19, top=.85, wspace=.5, width_ratios=[1.05, 1.05, 1.1])
    vals = {}; ks = np.array([1, 2, 4, 8, 16, 32])
    ax = fig.add_subplot(gs[0]); maze = csv('derived/maze_pool_scaling.csv')
    styles = [('q_select', '-', 'o', 'CoRe, Q-selected'), ('any', '--', None, 'CoRe, any correct'), ('chain0', ':', 'D', 'CoRe, chain 0')]
    for col, ls, marker, label in styles:
        rows = maze.pivot(index='seed', columns='K', values=col)[ks].to_numpy()
        band(ax, ks, rows, {"q_select": BLUE, "chain0": "#466D88", "any": TEAL}[col], marker, label=label, ls=ls, lw=1.2 if ls == '-' else .9, ms=3.2, alpha=.14 if ls == '-' else 0)
        vals[f'maze_{col}'] = rows.tolist()
    trm = oldarm('v5_M4', 'mz_trm').k1_chain0.to_numpy(); assert len(trm) == 3
    ax.errorbar(1, trm.mean(), yerr=trm.std(ddof=1), fmt='D', ms=3.6, color=GRAY, mfc='white', capsize=2, lw=.9, zorder=4, label='TRM, K=1')
    ax.scatter(np.full(3, 1.18), trm, s=9, color=GRAY, zorder=4)
    vals['maze_trm_k1'] = trm.tolist()
    log2k(ax); ax.set_ylim(0, 101); ax.set_xlabel('Evaluation chains K'); ax.set_ylabel('Test accuracy (%)'); grid(ax)
    ax.legend(loc='lower right', handlelength=1.6, fontsize=7); panel(ax, 'a', 'Maze-Unique')
    game = csv('audit_20261108/game24_seeds.csv'); game['spec'] = game.spec.str.strip()
    ep = game[game.spec == 'g16_compact']; assert sorted(ep.seed.unique()) == [0, 1, 2, 3]
    ax = fig.add_subplot(gs[1])
    for col, ls, marker, label in [('Verifier_at_K', '-', 'o', 'Verifier-selected'), ('strict_first', ':', 'D', 'First candidate')]:
        rows = ep.pivot(index='seed', columns='K', values=col)[ks].to_numpy()
        band(ax, ks, rows, BLUE if col == "Verifier_at_K" else TEAL, marker, label=label, ls=ls, lw=1.2, ms=3.2, alpha=.14)
        vals[f'game_{col}'] = rows.tolist()
    log2k(ax); ax.set_ylim(0, 48); ax.set_yticks([0, 15, 30, 45]); ax.set_xlabel('Evaluation chains K'); ax.set_ylabel('Test accuracy (%)', labelpad=1)
    grid(ax); ax.legend(loc='upper left'); panel(ax, 'b', 'Game-of-24')
    for metric, color, offset in [('Verifier_at_K', BLUE, 6), ('strict_first', TEAL, -10)]:
        last = np.mean(vals['game_' + metric], axis=0)[-1]
        ax.annotate(f'{last:.1f}', (ks[-1], last), xytext=(2, offset), textcoords='offset points',
                    ha='right', color=color, fontsize=7.4, weight='bold')
    ax = fig.add_subplot(gs[2])
    arms = [('g16_compact', 'Episodic, 16'), ('g16_refill', 'Refill, 16'), ('g8_compact', 'Episodic, 8'),
            ('g8_refill', 'Refill, 8'), ('g1_compact', 'Episodic, 1'), ('g1_refill', 'Refill, 1'), ('trm_g24', 'TRM')]
    rows = []
    for i, (spec, label) in enumerate(arms):
        d = game[(game.spec == spec) & (game.seed == 0) & (game.K == (1 if spec == 'trm_g24' else 8))]; assert len(d) == 1, spec
        f, v = float(d.strict_first.iloc[0]), float(d.Verifier_at_K.iloc[0]); rows.append((label, f, v))
        color = GRAY if spec == 'trm_g24' else BLUE
        ax.plot([f, v], [i, i], color=LIGHT, lw=1.65, zorder=1)
        ax.scatter(f, i, s=18, marker='D', facecolor='white', edgecolor=color, linewidth=.9, zorder=3)
        ax.scatter(v, i, s=20, marker='o', color=color, edgecolors='white', linewidths=.4, zorder=4)
    vals['game_single_run'] = rows
    ax.set_yticks(range(len(arms)), [a[1] for a in arms]); ax.invert_yaxis(); ax.set_xlim(0, 33); ax.set_xticks([0, 10, 20, 30])
    ax.set_xlabel('Test accuracy (%)'); grid(ax, 'x'); panel(ax, 'c', 'Game-of-24 by model')
    ax.legend(handles=[Line2D([], [], ls='none', marker='D', mfc='white', mec=BLUE, ms=4, label='First candidate'),
                       Line2D([], [], ls='none', marker='o', color=BLUE, ms=4, label='Verifier-selected')],
              loc='lower right', fontsize=7.35, handlelength=.8)
    save(fig, 'fig_cross_task', vals, ['data/derived/maze_pool_scaling.csv', 'data/audit_20261108/seed_metrics.csv', 'data/audit_20261108/game24_seeds.csv'])


def training_exposure():
    v = read('mechanism/visual_data.json'); runs = v['training']['runs']
    fig, axes = plt.subplots(2, 2, figsize=(6.75, 4.42)); fig.subplots_adjust(left=.09, right=.98, bottom=.12, top=.93, hspace=.62, wspace=.36)
    for ax, key, label, letter, title in [(axes[0, 0], 'fresh_smooth', 'Fresh examples per update', 'a', 'Fresh examples over training'),
                                          (axes[0, 1], 'residency_smooth', 'Slot residency (updates)', 'b', 'Slot residency over training')]:
        for seed in range(5):
            r = runs[f'r_rf_s{seed}']; hot = seed == 3
            ax.plot(np.asarray(r['update']) / 1000, r[key], color=VERM if hot else GRAY, lw=1.55 if hot else .85, alpha=1 if hot else .7, zorder=3 if hot else 2)
        ax.set_xlabel('Training update (thousand)'); ax.set_ylabel(label); ax.set_xticks([0, 20, 40, 60]); grid(ax); panel(ax, letter, title)
    axes[0, 0].legend(handles=[Line2D([], [], color=VERM, label='Degraded run (seed 3)'), Line2D([], [], color=GRAY, label='Seeds 0, 1, 2, 4')], loc='upper left')
    ax = axes[1, 0]; exposure = {}
    arms = [('local_reference', 'ft_b0', 'Episodic'), ('local_reference', 'ft_rf_e0', 'Refill'),
            ('lab3090_e2e6_20261024', 'ft_b0_cb', 'Reweighted\nepisodic'), ('lab3090_e2e6_20261024', 'ft_b0_x4', 'Episodic,\n4x updates')]
    for i, (cohort, spec, label) in enumerate(arms):
        y = oldarm(cohort, spec).fresh_examples.to_numpy() / 1000; exposure[label.replace('\n', ' ')] = y.tolist()
        ax.scatter(i + np.linspace(-.1, .1, len(y)), y, s=16, color=BLUE if 'Refill' in label else GRAY, edgecolors='white', linewidths=.4, zorder=3)
        ax.plot([i - .25, i + .25], [y.mean()] * 2, color=INK, lw=1.45, zorder=4)
        ax.annotate(f'{y.mean():.1f}', (i, y.max()), xytext=(0, 5), textcoords='offset points',
                    ha='center', va='bottom', color=BLUE if 'Refill' in label else MUTED, fontsize=7.6)
    ax.set_xticks(range(4), [a[2] + f'\nn={len(exposure[a[2].replace(chr(10), " ")])}' for a in arms]); ax.set_ylim(0, 350)
    ax.set_ylabel('Fresh examples (thousand)'); grid(ax); panel(ax, 'c', 'Fine-tuning exposure')
    ax = axes[1, 1]; train = [v['dwell']['training_exposure'][f'r_rf_s{s}']['dwell3_share'] for s in [2, 3, 4]]; ev = [v['dwell']['eval_exposure'][f's{s}_final'] for s in [2, 3, 4]]
    for i, (a, b) in enumerate(zip(train, ev)):
        ax.plot([a, b], [i, i], color=LIGHT, lw=1.4, zorder=1)
        ax.scatter(a, i, s=24, marker='D', facecolor='white', edgecolor=BLUE, linewidth=.9, zorder=3); ax.scatter(b, i, s=26, color=BLUE, edgecolors='white', linewidths=.4, zorder=3)
        ax.annotate(f'{a:.2f}', (a, i), xytext=(0, 5), textcoords='offset points', ha='center', fontsize=7)
        ax.annotate(f'{b:.1f}', (b, i), xytext=(0, 5), textcoords='offset points', ha='center', fontsize=7)
    ax.set_yticks(range(3), ['Seed 2', 'Seed 3', 'Seed 4']); ax.set_xscale('log'); ax.set_xlim(.3, 150); ax.set_xticks([.5, 2, 10, 50, 100], ['0.5', '2', '10', '50', '100']); ax.minorticks_off()
    ax.set_ylim(-.5, 2.9); ax.set_xlabel('Correct chain-steps with dwell ≥ 3 (%)'); grid(ax, 'x'); panel(ax, 'd', 'Long dwell in training and evaluation')
    ax.legend(handles=[Line2D([], [], ls='none', marker='D', mfc='white', mec=BLUE, ms=4, label='Training replay'),
                       Line2D([], [], ls='none', marker='o', color=BLUE, ms=4, label='Evaluation')], loc='upper left', ncol=2, handletextpad=.3)
    save(fig, 'fig_training_exposure', {'fine_tune_fresh_thousands': exposure, 'dwell3_train': train, 'dwell3_eval': ev},
         ['data/mechanism/visual_data.json', 'data/audit_20261108/seed_metrics.csv'])


def parameter_slices():
    z = np.load(DATA / 'mechanism/parameter_landscape.npz')
    fig, axes = plt.subplots(2, 2, figsize=(6.75, 4.85)); fig.subplots_adjust(left=.09, right=.84, bottom=.1, top=.93, wspace=.18, hspace=.42)
    vals = {}
    for row, (field, label) in enumerate([('task', 'Winner task loss'), ('q', 'Correctness loss, all chains')]):
        a, b = z['s2_' + field], z['s3_' + field]; lo, hi = min(a.min(), b.min()), max(a.max(), b.max()); norm = LogNorm(lo, hi)
        levels = np.geomspace(lo, hi, 7)[1:-1]
        for col, (seed, arr) in enumerate([(2, a), (3, b)]):
            ax = axes[row, col]; mesh = ax.pcolormesh(z['alpha'], z['beta'], arr, cmap=SEQ, norm=norm, shading='auto', edgecolors='face', linewidth=.04)
            ax.contour(z['alpha'], z['beta'], arr, levels=levels, colors='white', linewidths=.64, alpha=.93)
            i, j = np.unravel_index(np.argmin(arr), arr.shape)
            ax.scatter(0, 0, marker='+', s=40, color=INK, linewidth=1, zorder=4)
            ax.scatter(z['alpha'][j], z['beta'][i], s=36, facecolors='none', edgecolors=INK, linewidths=.9, zorder=4)
            ax.set_aspect('equal'); ax.set_xticks([-1, 0, 1]); ax.set_yticks([-1, 0, 1]); ax.set_xlabel('Direction α')
            if col == 0: ax.set_ylabel('Direction β')
            panel(ax, 'abcd'[row * 2 + col], f'{"Healthy" if seed == 2 else "Degraded"} · seed {seed}')
            ax.text(.04, .905 if row == 1 and col == 1 else .047, f'Min. {arr.min():.3g}', transform=ax.transAxes, fontsize=7.35,
                    ha='left', color=INK, bbox=dict(facecolor='white', edgecolor='none', alpha=.95, pad=1.4))
            vals[f's{seed}_{field}'] = {'min': float(arr.min()), 'max': float(arr.max()), 'grid_argmin': [float(z['alpha'][j]), float(z['beta'][i])]}
        cb = fig.colorbar(mesh, cax=fig.add_axes([.87, .58 if row == 0 else .1, .018, .33])); cb.set_label(label + ' (log scale)', fontsize=8); cb.ax.tick_params(labelsize=7)
        ticks = [x for x in [0.001, 0.01, 0.1, 1, 2, 3] if lo <= x <= hi]; cb.set_ticks(ticks, labels=[f'{x:g}' for x in ticks]); cb.ax.minorticks_off()
    save(fig, 'fig_parameter_slices', vals, ['data/mechanism/parameter_landscape.npz', 'data/mechanism/parameter_landscape.json'])


def highlight(ok):
    left = [c for c in range(ok.shape[1]) if ok[:, c].any() and not ok[-1, c]]
    good = np.flatnonzero(ok[-1]); return left[0] if left else int(good[0]) if len(good) else 0


def trajectory_dwell():
    z = np.load(DATA / 'mechanism/seed3_traj_20261016.npz'); meta = read('mechanism/seed3_traj_20261016.json')
    v = read('mechanism/visual_data.json')['dwell']; ci = read('derived/dwell_intervals.json')
    fig = plt.figure(figsize=(6.75, 6.12)); vals = {}
    gs = fig.add_gridspec(3, 4, left=.08, right=.98, bottom=.08, top=.916, hspace=.64, wspace=.28, height_ratios=[1, 1, 1.15])
    for row, (model, name) in enumerate([('s3_final', 'Degraded'), ('s2_final', 'Healthy')]):
        for col, puzzle in enumerate([0, 78, 978, 447]):
            ax = fig.add_subplot(gs[row, col]); p = f'{model}_p{puzzle}_'; coords = z[p + 'coords']; ok = z[p + 'ok']; chain = highlight(ok)
            for c in range(32):
                ax.plot(coords[:, c, 0], coords[:, c, 1], color=LIGHT, lw=.48, alpha=.52)
            ax.plot(coords[:, chain, 0], coords[:, chain, 1], color=INK, lw=1.02)
            ax.scatter(coords[0, :, 0], coords[0, :, 1], marker='^', s=7, facecolors='white', edgecolors=INK, linewidths=.3)
            ax.scatter(coords[-1, :, 0], coords[-1, :, 1], marker='D', s=9, c=[GREEN if t else VERM for t in ok[-1]], edgecolors='white', linewidths=.25, zorder=3)
            for t in range(16):
                good = bool(ok[t, chain])
                ax.scatter(*coords[t + 1, chain], marker='o' if good else 's', s=7, color=GREEN if good else VERM, edgecolors='white', linewidths=.2, zorder=4)
            var = sum(meta['models'][model]['part_b'][str(puzzle)]['pca_var_ratio'])
            panel(ax, 'abcdefgh'[row * 4 + col], f'{name} · {puzzle}', pad=21)
            ax.margins(.085)
            ax.text(0, 1.12, f'{int(ok[-1].sum())}/32 correct · PCs {var * 100:.0f}%', transform=ax.transAxes, ha='left', va='bottom', fontsize=7, color=MUTED)
            # A fixed number of marks makes even coincident endpoints visible.
            for i, success in enumerate(ok[-1]):
                ax.add_patch(Rectangle((i / 32, 1.028), .025, .055 if success else .026,
                                       facecolor=GREEN if success else VERM, edgecolor='none',
                                       transform=ax.transAxes, clip_on=False))
            ax.set_xticks([]); ax.set_yticks([]); ax.set_xlabel('PC 1', labelpad=1)
            if col == 0: ax.set_ylabel('PC 2')
            vals[f'{model}_p{puzzle}'] = {'highlight_chain': chain, 'correct_t16': int(ok[-1].sum()), 'variance': var}
    ax = fig.add_subplot(gs[2, :2]); floor = .006; x = np.arange(1, 11)
    for model, label, color, marker in [('s3_final', 'Degraded (seed 3)', VERM, 'o'), ('s2_final', 'Healthy (seed 2)', BLUE, 's'), ('s4_final', 'Healthy (seed 4)', SKY, '^')]:
        h = ci['hazard'][model]; pct, lo, hi = np.array(h['pct']), np.array(h['lo']), np.array(h['hi']); pos = pct > 0
        ax.errorbar(x[pos], pct[pos], yerr=[pct[pos] - np.maximum(lo[pos], floor), hi[pos] - pct[pos]], fmt=marker + '-', color=color, ms=3.4,
                    mec='white', mew=.4, lw=1, elinewidth=.8, capsize=1.5, label=label)
        ax.scatter(x[~pos], np.full((~pos).sum(), floor), marker=marker, s=14, facecolors='white', edgecolors=color, linewidths=.8, zorder=3)
        vals[f'hazard_{model}'] = h
    ax.set_yscale('log'); ax.set_ylim(floor / 1.6, 400); ax.set_yticks([.01, .1, 1, 10], ['0.01', '0.1', '1', '10']); ax.minorticks_off()
    ax.set_xticks([1, 3, 5, 7, 10], ['1', '3', '5', '7', '10+']); ax.set_xlabel('Steps correct so far (dwell)'); ax.set_ylabel('Next step wrong (%)')
    grid(ax); panel(ax, 'i', 'Escape within 16 steps')
    hs, ls = ax.get_legend_handles_labels()
    hs.append(Line2D([], [], ls='none', marker='s', mfc='white', mec=GRAY, ms=4)); ls.append('No escape observed')
    ax.legend(hs, ls, loc='upper left', ncol=2, fontsize=7, handletextpad=.4, columnspacing=.9)
    ax = fig.add_subplot(gs[2, 2:]); x = np.arange(1, 13); r = ci['reentry']['s3_final']
    ax.fill_between(x, r['lo'], r['hi'], color=VERM, alpha=.18, lw=0)
    ax.plot(x, r['pct'], 'o-', color=VERM, ms=3.4, mec='white', mew=.4, lw=1.4, label='Degraded run (seed 3)')
    ax.plot(x, v['nulls']['rate_matched']['reentry']['pct'], '--', color=GRAY, lw=1, label='Rate-matched null')
    ax.plot(x, v['nulls']['per_puzzle']['reentry']['pct'], ':', color=INK, lw=1.1, label='Per-puzzle null')
    ax.set_xticks([1, 3, 6, 9, 12], ['1', '3', '6', '9', '12+']); ax.set_xlabel('Steps wrong so far'); ax.set_ylabel('Next step correct (%)')
    grid(ax); panel(ax, 'j', 'Return to a correct answer'); ax.legend(loc='upper right', fontsize=7)
    save(fig, 'fig_trajectory_dwell', vals, ['data/mechanism/seed3_traj_20261016.npz', 'data/mechanism/seed3_traj_20261016.json',
                                            'data/mechanism/visual_data.json', 'data/derived/dwell_intervals.json'])


def depth_coverage():
    d = read('mechanism/depth_breadth.json'); r = d['runs']['r_rf_s0']
    fig, axes = plt.subplots(1, 3, figsize=(6.75, 2.8)); fig.subplots_adjust(left=.075, right=.985, bottom=.2, top=.86, wspace=.55)
    fail = np.asarray(r['fail']); cover = 100 * (1 - fail); ax = axes[0]
    mesh = ax.pcolormesh(np.arange(1, 17), np.arange(1, 33), cover, shading='auto', edgecolors='face', linewidth=.05, cmap=SEQ, vmin=0, vmax=100)
    cs = ax.contour(np.arange(1, 17), np.arange(1, 33), cover, levels=[50, 90, 99], colors=[INK, 'white', 'white'], linewidths=.7)
    # Place the 50% callout inside the plot, clear of the tightly spaced left contours.
    ax.clabel(cs, levels=[90, 99], fmt=lambda v: f'{v:.0f}%', colors='white', fontsize=7.3, inline=True)
    contour = cs.allsegs[0][0]
    tip = contour[np.argmin(np.abs(contour[:, 1] - 12))]
    ax.annotate('50%', tip, xytext=(4.85, 11.75), va='center', ha='center', fontsize=7.3, color='white',
                arrowprops=dict(arrowstyle='-', color='white', lw=.75, shrinkA=1, shrinkB=0))
    ax.set_xlabel('Depth T'); ax.set_ylabel('Chains K'); ax.set_xticks([1, 8, 16]); ax.set_yticks([1, 8, 16, 32]); panel(ax, 'a', 'Coverage · run 0')
    cb = fig.colorbar(mesh, ax=ax, pad=.04, fraction=.06); cb.ax.tick_params(labelsize=7); cb.set_label('Any correct (%)', fontsize=7)
    ax = axes[1]; pairs = r['pairs']
    for i, k in enumerate([2, 4, 8, 16]):
        mask = np.asarray(pairs['k']) == k
        ax.plot(np.asarray(pairs['t'])[mask], np.asarray(pairs['g'])[mask], ['o', 's', '^', 'D'][i], color=[BLUE, ORANGE, TEAL, SKY][i], ms=3.4, label=f'K={k}', mec='white', mew=.4)
    ts = np.arange(3, 17); ax.plot(ts, (ts - r['T0']) / (16 - r['T0']), color=INK, lw=.8, label='Linear fit')
    ax.set_xlabel('Depth T'); ax.set_ylabel('Identified time change g'); ax.set_xticks([4, 8, 12, 16]); grid(ax)
    panel(ax, 'b', 'Effective depth · run 0'); ax.legend(ncol=2, handlelength=.8, columnspacing=.7, loc='upper left')
    series = {}; ramp = ['#71A9CC', '#327CB6', '#0E345F']
    for i, budget in enumerate([16, 32, 64]):
        rows = np.array([[d['runs'][f'r_rf_s{s}']['frontier'][str(budget)]['coverage_pct'][str(t)] for t in [4, 8, 16]] for s in [0, 1, 2]])
        band(axes[2], [4, 8, 16], rows, ramp[i], ['o', 's', '^'][i], label=f'{budget} chain-steps'); series[f'{budget}'] = rows.tolist()
    ax = axes[2]; ax.set_xscale('log', base=2); ax.set_xticks([4, 8, 16], ['4', '8', '16']); ax.minorticks_off()
    ax.set_xlabel('Depth T at fixed K×T'); ax.set_ylabel('Any correct (%)'); ax.set_ylim(83, 101); grid(ax)
    panel(ax, 'c', 'Fixed budget'); ax.legend(loc='lower right')
    save(fig, 'fig_depth_coverage', {'seed0_T0': r['T0'], 'fixed_budget': series}, ['data/mechanism/depth_breadth.json'])


def readout_seeds():
    new = csv('audit_20261116/seed_metrics.csv'); key = {'winner': 'r_rf', 'random': 'r_rf_rand', 'mean': 'r_rf_mean_ck'}
    fig = plt.figure(figsize=(6.75, 2.90)); gs = fig.add_gridspec(1, 3, left=.075, right=.985, bottom=.2, top=.8, wspace=.7, width_ratios=[.9, 1.15, 1.1])
    ax = fig.add_subplot(gs[0]); vals = {}
    for r, (name, color, marker) in RULES.items():
        d = new[new.arm == key[r]].sort_values('seed')
        for _, row in d.iterrows():
            ax.plot([0, 1], [row.ro_fixed_chain0, row.ro_x2_chain0], color=color, lw=1.35 if r == "winner" else .95, marker=marker, ms=3.4, mec='white', mew=.4)
            if r == 'winner':
                ax.text(-.09, row.ro_fixed_chain0, f'run {row.seed}', fontsize=7, ha='right', va='center', color=MUTED)
        vals[r] = {'fixed': d.ro_fixed_chain0.tolist(), 'commit': d.ro_x2_chain0.tolist()}
    ax.set_xticks([0, 1], ['Fixed,\nstep 16', 'Commit-x2']); ax.set_xlim(-.6, 1.2); ax.set_ylim(50, 92); grid(ax)
    ax.set_ylabel('Chain-0 accuracy (%)'); panel(ax, 'a', 'Paired readouts')
    ax = fig.add_subplot(gs[1]); groups = []
    for r in ['winner', 'random', 'mean']:
        d = new[new.arm == key[r]]; groups.append((RULES[r][0] + '\n(from scratch)', (d.ro_x2_chain0 - d.ro_fixed_chain0).to_numpy(), RULES[r][1], RULES[r][2]))
    prelim = oldarm('core4090_20261024', 'r_rf'); maze = oldarm('v5_M4', 'mz_r8')
    groups.append(('Repeat runs', (prelim.readout_x2_chain0 - prelim.readout_fixed_chain0).to_numpy(), BLUE, 'o'))
    groups.append(('Maze', (maze.readout_x2_chain0 - maze.readout_fixed_chain0).to_numpy(), GRAY, 'D'))
    for i, (label, delta, color, marker) in enumerate(groups):
        jitter = np.linspace(-.12, .12, len(delta)) if len(delta) > 1 else [0]
        ax.scatter(delta, i + np.asarray(jitter), s=17, color=color, marker=marker, edgecolors='white', linewidths=.4, zorder=3)
        vals[label] = delta.tolist()
    ax.axvline(0, color=GRAY, lw=.7); ax.set_xscale('symlog', linthresh=1); ax.set_xlim(-4, 50)
    ax.set_xticks([-2, 0, 1, 10, 30], ['\u22122', '0', '1', '10', '30']); ax.minorticks_off()
    ax.set_yticks(range(len(groups)), [g[0] for g in groups]); ax.invert_yaxis(); grid(ax, 'x')
    ax.set_ylim(len(groups) - .52, -.52)
    for i in range(0, len(groups), 2):
        ax.axhspan(i - .47, i + .47, zorder=-2, color='#EFF5F9', lw=0)
    # Display the two largest changes from the winning training rule.
    for idx, delta in enumerate(groups[0][1]):
        if delta >= 5:
            ax.annotate(f'+{delta:.2f}', (delta, np.linspace(-.12, .12, len(groups[0][1]))[idx]),
                        xytext=(-4, 3 if idx == 1 else -8), textcoords='offset points',
                        ha='right', fontsize=7.1, color=BLUE)
    ax.set_xlabel('Commit-x2 − fixed (pp)'); panel(ax, 'b', 'Change by run')
    val = csv('derived/fromscratch_validation.csv'); ax = fig.add_subplot(gs[2])
    for r, (name, color, marker) in RULES.items():
        for s in range(3):
            d = val[(val.rule == r) & (val.seed == s)].sort_values('update')
            ax.plot(d['update'] / 1000, d.q8, color=color, lw=.9, marker=marker, ms=2.2, mec='white', mew=.3)
    ax.set_xlim(-2, 69); ax.set_xticks([0, 20, 40, 60]); ax.set_ylim(0, 104); grid(ax)
    ax.set_xlabel('Updates (thousands)'); ax.set_ylabel('Validation Q@8 (%)', labelpad=1); panel(ax, 'c', 'Selection from scratch')
    fig.legend(handles=rule_handles(styles=False), loc='upper center', ncol=3, bbox_to_anchor=(.53, 1.0), columnspacing=1.4)
    save(fig, 'fig_readout_seeds', vals, ['data/audit_20261116/seed_metrics.csv', 'data/audit_20261108/seed_metrics.csv', 'data/derived/fromscratch_validation.csv'])


def main():
    funcs = [competition, readout_dynamics, cross_task, training_exposure, parameter_slices, trajectory_dwell, depth_coverage, readout_seeds]
    selected = sys.argv[1:]
    for fn in funcs:
        if not selected or fn.__name__ in selected:
            fn(); print(fn.__name__ + ' rendered', flush=True)
    target = PAPER / 'evidence/data_figure_receipts.json'
    target.parent.mkdir(exist_ok=True)
    prior = json.loads(target.read_text()) if target.exists() else {}
    prior.update(RECEIPTS); target.write_text(json.dumps(prior, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()

