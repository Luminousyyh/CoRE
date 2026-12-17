# CoRe theory proofs

The project uses Lean 4.33.1 and pins mathlib to
`0df444a360eaa60ab8c11dca51a86af692955474`. The complete dependency revisions
are recorded in `lake-manifest.json`.

From this directory, install the pinned dependencies and their build cache with

```sh
lake update
lake exe cache get
```

Then run the proof build and declaration-level axiom audit with

```sh
python verify.py
```

The script builds the aggregate `CoRe` module, checks every public theorem and
lemma in the proof modules, and writes `verification/receipt.json`. Each proof
may use Lean's standard `propext`, `Quot.sound` and `Classical.choice` axioms.
The audit rejects any other reported dependency, including unfinished proof
terms. A source scan also rejects unused unfinished private proofs and project
axiom declarations. The receipt requires the proof sources to remain unchanged
throughout the build and axiom audit. Compiler logs remain in `verification/`
for inspection. The verifier's regression checks run with
`python -m pytest tests/test_verifier.py -q` from this directory.

`coverage.md` maps the manuscript's mathematical statements to declarations and
identifies open obligations. A passing kernel and axiom audit certifies the
declared statements. Completion of the manuscript formalization also requires
every clause in that coverage ledger to be discharged with the same quantifiers,
probability laws and limits as the manuscript.

Numerical regression receipts are in the manuscript's `data/` directory. They
have their own source fingerprints and do not replace the clause coverage audit.
