"""Exact finite-pool readout diagnostics on stored validation trajectories.

No model loading, sampling, or network access. The five preliminary runs form
one cohort. Training ablations in the same archive are not pooled with them.
"""
from itertools import combinations
from math import comb
import hashlib
import json
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "paper/data/mechanism"
OUT = ROOT / "experiments/terminal_oracle.json"
N, M, H = 2048, 8, 16


def read(ok, q, commit):
    positive = q > 0
    pairs = positive[1:] & positive[:-1]
    first = np.where(pairs.any(0), pairs.argmax(0) + 1, H - 1)
    if not commit:
        first.fill(H - 1)
    i, j = np.indices(first.shape)
    return ok[first, i, j], q[first, i, j], first


def evaluate(correct, score, ever, terminal):
    """Test the counting formula independently by enumerating all 255 subsets."""
    order = np.argsort(-score, axis=1, kind="stable")
    by_rank = np.take_along_axis(correct, order, axis=1)
    totals = by_rank.sum(axis=0).astype(int).tolist()
    result = {"correct_by_rank": totals, "subsets": []}
    full = by_rank[:, 0]
    retained = correct.any(1)
    result["full"] = {
        "never_hit": int((~ever).sum()),
        "unavailable": int((ever & ~retained).sum()),
        "missed_selection": int((retained & ~full).sum()),
        "selected": int(full.sum()),
        "gain_over_terminal": int((~terminal & full).sum()),
        "loss_to_terminal": int((terminal & ~full).sum()),
    }
    assert not np.any(~ever & retained)
    assert sum(list(result["full"].values())[:4]) == N
    for k in range(1, M + 1):
        top, low, high, oracle = [], [], [], []
        for cols in combinations(range(M), k):
            s = score[:, cols]
            c = correct[:, cols]
            tie = s == s.max(1, keepdims=True)
            best = s.argmax(1)  # ascending index breaks ties
            top.append(int(c[np.arange(N), best].sum()))
            low.append(int((c | ~tie).all(1).sum()))
            high.append(int((c & tie).any(1).sum()))
            oracle.append(int(c.any(1).sum()))
        # Entirely integer checks, including the increment identity.
        count = comb(M, k)
        assert len(top) == count
        assert sum(top) == sum(comb(M - 1 - j, k - 1)*v for j, v in enumerate(totals))
        if k > 1:
            prev = result["subsets"][-1]
            numerator = sum(top)*prev["count"] - prev["correct_sum"]*count
            gaps = sum(r*comb(M - r, k-1)*(totals[r-1] - totals[r]) for r in range(1, M))
            assert numerator*(M-k+1) == gaps*count
        result["subsets"].append(dict(
            k=k, count=count, correct_sum=sum(top), oracle_sum=sum(oracle),
            worst_ties_sum=sum(low), best_ties_sum=sum(high),
            minimum=min(top), maximum=max(top), worst_subset_and_ties=min(low),
            best_subset_and_ties=max(high), best_tie_wins=sum(v > int(terminal.sum()) for v in high),
            beating_full_terminal_oracle=sum(v > int(terminal.sum()) for v in top),
            robust_wins=sum(v > int(terminal.sum()) for v in low)))
        if k == 3:
            result["triples"] = [
                dict(indices=list(cols), correct=a, worst_ties=b, best_ties=d)
                for cols, a, b, d in zip(combinations(range(M), k), top, low, high)
            ]
    return result, full


def timing_controls(ok, q):
    """Compare simple read times on the identical eight-chain validation pool."""
    i, j = np.indices(q.shape[1:])

    def count(t):
        val, ans = q[t, i, j], ok[t, i, j]
        # Direct comparison of correct and incorrect maxima, including ties.
        good = np.max(np.where(ans, val, -np.inf), axis=1)
        bad = np.max(np.where(~ans, val, -np.inf), axis=1)
        selected = ans[np.arange(N), val.argmax(axis=1)]
        return dict(selected=int(selected.sum()), worst_ties=int((good > bad).sum()),
                    best_ties=int((good >= bad).sum()), any_correct=int(ans.any(1).sum()))

    out = dict(fixed_by_step=[count(t) for t in range(H)], peak=count(q.argmax(axis=0)))
    for d in (1, 2, 3):
        step = np.full(i.shape, H - 1)
        for t in range(H - 1, d - 2, -1):
            step[(q[t+1-d:t+1] > 0).all(axis=0)] = t
        out[f"x{d}"] = count(step)
        shared = step.min(axis=1, keepdims=True)
        out[f"shared{d}"] = count(shared)
        def select(times):
            col = q[times, i, j].argmax(axis=1)
            return ok[times, i, j][np.arange(N), col]
        own, pool = select(step), select(shared)
        wins, losses = int((own & ~pool).sum()), int((pool & ~own).sum())
        assert wins - losses == out[f"x{d}"]["selected"] - out[f"shared{d}"]["selected"]
        out[f"paired{d}"] = dict(individual_only=wins, shared_only=losses)
    return out


def compute():
    source = DATA / "seed3_dwell_20261017.npz"
    archived = json.loads((DATA / "commit_readout_20261020.json").read_text(encoding="utf8"))
    results = dict(puzzles=N, chains=M, horizon=H, split="preliminary validation",
                   post_hoc=True, tiebreak="lowest chain index",
                   source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(), seeds=[])
    with np.load(source, allow_pickle=False) as saved:
        for seed in range(5):
            key = f"s{seed}_final"
            ok = saved[key+"_ok"][:H]
            q = saved[key+"_q"][:H].astype(np.float64)
            assert ok.shape == q.shape == (H, N, M) and ok.dtype == bool and np.isfinite(q).all()
            terminal = ok[-1].any(1)
            ever = ok.any(axis=(0, 2))
            item = dict(seed=seed, terminal_oracle=int(terminal.sum()), ever_hit=int(ever.sum()))
            choices = []
            for rule in ("fixed", "x2"):
                c, s, first = read(ok, q, rule == "x2")
                summary, selected = evaluate(c, s, ever, terminal)
                ref = archived["models"][f"s{seed}"]["T16"][rule]
                assert ref["q_select"] == selected.mean()
                assert ref["any"] == c.any(1).mean()
                assert ref["mean_steps"] == (first + 1).mean()
                assert ref["per_chain"] == c.mean()
                item[rule] = summary
                choices.append(selected)
            item["changed_to_correct"] = int((choices[1] & ~choices[0]).sum())
            item["changed_to_wrong"] = int((choices[0] & ~choices[1]).sum())
            controls = timing_controls(ok, q)
            item["controls"] = controls
            best_q = max(v["best_ties"] for v in controls["fixed_by_step"])
            best_any = max(v["any_correct"] for v in controls["fixed_by_step"])
            assert controls["x1"]["worst_ties"] >= best_q
            assert controls["x1"]["worst_ties"] > controls["x2"]["best_ties"]
            if seed == 3:
                assert best_any == 2000 and best_q == 1957
                assert item["x2"]["subsets"][3]["worst_subset_and_ties"] == 2004
                assert item["x2"]["subsets"][2]["worst_subset_and_ties"] < best_any
            for name, row in [("fixed", controls["fixed_by_step"][-1]), ("x2", controls["x2"])]:
                pool = item[name]["subsets"][-1]
                assert row["selected"] == pool["correct_sum"]
                assert row["worst_ties"] == pool["worst_ties_sum"]
                assert row["best_ties"] == pool["best_ties_sum"]
                assert row["any_correct"] == pool["oracle_sum"]
            results["seeds"].append(item)
    return results


def main():
    results = compute()
    for row in results["seeds"]:
        k3 = row["x2"]["subsets"][2]
        if row["seed"] == 3:
            assert k3["worst_subset_and_ties"] == 1990 and k3["robust_wins"] == 56
            assert row["x2"]["subsets"][1]["best_subset_and_ties"] == 1982
            assert all(b["robust_wins"] == b["count"] for b in row["x2"]["subsets"][2:])
            assert row["terminal_oracle"] == 1983
            assert row["x2"]["full"]["selected"] == 2029
            assert row["fixed"]["full"]["selected"] == 1472
        else:
            assert not any(b["best_tie_wins"] for b in row["x2"]["subsets"])
        print(row["seed"], "full terminal oracle", row["terminal_oracle"],
              "x2 at k=8", row["x2"]["full"]["selected"],
              "worst k=3 incl. ties", k3["worst_subset_and_ties"],
              "robust triples", k3["robust_wins"])
    OUT.write_text(json.dumps(results, indent=2) + "\n", encoding="utf8")


if __name__ == "__main__":
    main()

