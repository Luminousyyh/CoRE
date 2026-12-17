"""Render the validation-only, fixed-pool timing comparison."""
import hashlib
import json
from draw_data_figures import (BLUE, GREEN, VERM, INK, MUTED, GRID, DATA, PAPER,
                               OUT, plt, np, panel, grid)

src = PAPER.parent / "experiments/terminal_oracle.json"
raw = json.loads(src.read_text(encoding="utf8"))
assert raw["source_sha256"] == hashlib.sha256((DATA / "mechanism/seed3_dwell_20261017.npz").read_bytes()).hexdigest()
seeds = raw["seeds"]
assert raw["puzzles"] == 2048 and [s["seed"] for s in seeds] == list(range(5))
run = seeds[3]
fixed = run["controls"]["fixed_by_step"]
ceiling = max(v["any_correct"] for v in fixed)
fig = plt.figure(figsize=(6.75, 1.95))
a = fig.add_axes([.080, .231, .238, .622])
b = fig.add_axes([.406, .231, .261, .622])
c = fig.add_axes([.705, .231, .288, .622])
panel(a, "a", "One shared step, seed 3")
panel(b, "b", "Commit-x2, seed 3")
panel(c, "c", "Across all five seeds")
x = np.arange(1, raw["horizon"]+1)
for key, color, marker in [("any_correct", VERM, "s"), ("selected", BLUE, "o")]:
    vals = np.array([v[key] for v in fixed])
    a.plot(x, vals, lw=1.15, color=color, marker=marker, ms=2.65, mew=0)
a.text(15.92, 2125, "Oracle, 8 chains", color=VERM, ha="right", fontsize=7.65)
a.text(15.92, 1120, "Q, 8 chains", color=BLUE, ha="right", fontsize=7.65)
a.set(xticks=[1,4,8,12,16], yticks=[0,500,1000,1500,2000], xlim=(.7,16.3),
      ylim=(0,2380), xlabel="Shared step", ylabel="Puzzles solved")
grid(a)
for item in run["x2"]["subsets"][1:]:
    k = item["k"]
    lo, hi = item["worst_subset_and_ties"], item["best_subset_and_ties"]
    b.vlines(k, lo, hi, color=BLUE, lw=1.65)
    b.scatter([k,k],[lo,hi],s=9, color=BLUE, edgecolors="none", zorder=3)
    b.scatter(k,item["correct_sum"]/item["count"],s=12,color="white",edgecolors=BLUE,lw=.85,zorder=4)
for y in (ceiling, run["terminal_oracle"]):
    b.axhline(y, color=VERM, lw=.9, ls=(0,(3,2)),zorder=1.75)
b.text(1.62,ceiling+3,"Best",fontsize=7.5,color=VERM)
b.text(4.05,run["terminal_oracle"]+3,"Terminal", fontsize=7.5,color=VERM)
b.set(xlim=(1.47,8.5), ylim=(1953,2036), xticks=range(2,9),
      yticks=[1960,1983,2000,2020],xlabel="Chains retained")
grid(b)
c.set(xlim=(0,1),ylim=(0,6.25))
c.axis("off")
cols=[.016,.465,.716,.968]
for t,pos in zip(["Seed","4 vs. 8","x1","x2"],cols):
    c.text(pos,5.86,t,ha="left" if pos==cols[0] else "right",va="center",fontsize=8,weight="bold")
c.axhline(5.28, color=MUTED,lw=.6)
for s in seeds:
    f=s["controls"]["fixed_by_step"]
    best_o=max(v["any_correct"] for v in f)
    best_q=max(v["best_ties"] for v in f)
    values = (s["x2"]["subsets"][3]["worst_subset_and_ties"] - best_o,
              s["controls"]["x1"]["worst_ties"] - best_q,
              s["controls"]["x2"]["worst_ties"] - best_q)
    y=4.75-s["seed"]
    if s["seed"]==3:
        c.axhspan(y-.5,y+.5,color="#EAF2F9",lw=0)
    c.text(cols[0]+.047,y,str(s["seed"]),ha="center",va="center",fontsize=8.25)
    for pos,v in zip(cols[1:], values):
        c.text(pos,y,(f"{v:+d}" if v else "0").replace("-","−"),ha="right",va="center",
               color=GREEN if v>0 else MUTED if v<0 else INK,fontsize=8.25,
               weight="bold" if v>0 else "normal")
c.axhline(.21, color=MUTED,lw=.6)
c.text(.5,-.80,"Lower bound on gain (puzzles)",ha="center",va="center",fontsize=7.85)
for ext,meta in [("pdf",{"CreationDate":None}),("svg",{"Date":None})]:
    fig.savefig(OUT / ("fig_terminal_oracle."+ext),metadata=meta)
plt.close(fig)
