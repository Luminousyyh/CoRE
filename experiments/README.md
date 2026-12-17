# Scope of the evidence

## Export and provenance

This release includes the solver components, a CPU test, numeric inputs for the paper, data-figure scripts, a preprint and a Lean project. It omits training infrastructure, original puzzle corpora, model weights, private logs and remote launchers. It supports recomputing the reported contrasts. It cannot reproduce a full training study from the repository alone.

Seven files under `crrm_lab/` match their recorded v6 manifest digests. The common path helper points to this checkout. The [source register](source_versions.json) also preserves hashes from two historical checkouts. In particular, historical training, model and refill sources differ. The hash pairs do not identify every evaluated checkpoint or establish that every historical result used these exact sources. The compatible protocol and upstream model components are included for the CPU example.

[Numeric input hashes](../paper/data/source_manifest.json) refer to the public export. Machine identifiers and internal file references are omitted or replaced with opaque codes. Figure inputs are reduced to data used by the analysis where practical. The trajectory illustration includes a single example Sudoku and selected low-dimensional projections. The hashes establish file integrity, not the correctness of the original observations.

## Contrasts

- Fine-tuning uses the `v6_M1a` cohort and five parent indices. For each parent subtract the random or mean-loss result from the winner result. Average those paired differences in percentage points. The scatter reports sample standard deviation.
- From-scratch results use three runs per arm from the later audit. Retain all runs, including the low-scoring winner. Report the run means and standard deviations separately.
- K1 uses the designated single chain. K8 selection and any-candidate coverage use different readout rules. The latter may use the correct labels and is an oracle diagnostic.
- The readout comparisons use their own fixed-chain controls. The paper reports the unresolved checkpoint-identity and exposure limitations. Readout depth does not measure wall-clock latency.

The data script regenerates the result macros and empirical tables from the checked inputs. Historical scalar macros and cited external baseline values are retained as recorded. The method diagram combines a training schematic with the first three recorded chains of the illustrative Sudoku rollout. The dynamic figures use the exported data. The CPU test uses a small synthetic batch to check execution only.

## Timing on the same validation trajectories

Run `python -m experiments.terminal_oracle` from the repository root with NumPy installed. It reads the first 16 steps of the preliminary Sudoku-Extreme trajectories in `seed3_dwell_20261017.npz`. Despite the filename, the file contains all five preliminary seeds. The analysis enumerates every nonempty subset of the eight paths for both terminal selection and commit-x2. It checks both rank identities using integers and matches published aggregate readouts to their original summary. The JSON file records every triple and the extreme counts for each size.

The comparator may consult labels to choose the best board from all eight chains at one global step chosen in hindsight. Allowing the oracle to choose a different step for each puzzle would instead give ever-hit coverage. The string `shared1` in the JSON denotes a different, implementable rule. It reads all chains together when the first chain on that puzzle emits a positive score. The paired counts compare it with separate read times. Computation consumes the entire recorded horizon for all policies.

The analysis uses the same validation trajectories for exploration and measurement. No checkpoint has been retrained or evaluated afresh. The fixed subsets share puzzles and trajectories. Their number is not a statistical sample size.

## Proof scope

The archived receipt covers 441 declarations and gives file hashes. The verification script checks that these hashes still match. To execute the Lean kernel and audit again, follow the [Lean instructions](../formal/README.md). The correspondence ledger preserves original section names. The new finite-pool rank and timing proofs are in `paper/appendix/verification.tex` and **outside the Lean audit**. Neither the kernel audit nor a correspondence table validates experimental assumptions.

