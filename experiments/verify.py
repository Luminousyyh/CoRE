"""Offline integrity and paired-contrast checks. Requires only Python 3.10+."""
import csv
import hashlib
import json
from pathlib import Path
from statistics import mean, stdev

ROOT = Path(__file__).resolve().parents[1]


def read(relative):
    return json.loads((ROOT / relative).read_text(encoding="utf-8"))


def check(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise RuntimeError(f"Hash mismatch: {path}")


def records(name):
    with (ROOT / "paper/data" / name).open(encoding="utf-8-sig", newline="") as data:
        return list(csv.DictReader(data))


def main():
    inputs = read("paper/data/source_manifest.json")["inputs"]
    for item in inputs:
        check(ROOT / "paper" / item["path"], item["sha256"])
    source = read("experiments/source_versions.json")
    for name, version in source.items():
        if "sha256" in version:
            check(ROOT / name, version["sha256"])
    receipt = read("formal/verification/receipt.json")
    for name, expected in receipt["source_sha256"].items():
        check(ROOT / "formal" / name.replace(chr(92), "/"), expected)
    if (not receipt["kernel_and_axiom_check_passed"] or receipt["unexpected_axioms"]
            or receipt["missing_axiom_reports"] or len(receipt["theorems"]) != receipt["theorem_count"]):
        raise RuntimeError("Incomplete archived declaration report")
    print(len(inputs), "numeric inputs checked.")
    print(len(receipt["source_sha256"]), "files match the archived Lean receipt;",
          receipt["theorem_count"], "declarations. No new kernel build.")
    old = [r for r in records("audit_20261108/seed_metrics.csv") if r["cohort"] == "v6_M1a"]
    new = records("audit_20261116/seed_metrics.csv")

    def values(rows, field, key, n):
        samples = sorted((int(r["seed"]), float(r["k1_chain0"]))
                         for r in rows if r[field].strip() == key)
        if [s for s, _ in samples] != list(range(n)):
            raise ValueError("Missing, duplicate or unmatched seed: " + key)
        return [v for _, v in samples]

    winner = values(old, "spec", "ft_rf_e0", 5)
    for spec, expected in (("ft_rf_e0_rand", 35.64), ("ft_rf_e0_mean_ck", 17.99)):
        other = values(old, "spec", spec, 5)
        differences = [a - b for a, b in zip(winner, other)]
        if min(differences) <= 0 or round(mean(differences), 2) != expected:
            raise ValueError("Mismatch in matched comparison: " + spec)
        print(f"winner minus {spec}: {mean(differences):+.2f} pp (SD {stdev(differences):.2f}, n=5)")
    for key in ("r_rf", "r_rf_rand", "r_rf_mean_ck"):
        rows = values(new, "arm", key, 3)
        print(f"scratch {key}: {mean(rows):.2f}% (SD {stdev(rows):.2f}, n=3)")


if __name__ == "__main__":
    main()

