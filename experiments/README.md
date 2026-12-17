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

The data script regenerates the result macros and empirical tables from the checked inputs. Historical scalar macros, the method drawing and the cited external baseline values are retained as recorded. The dynamic figures use the exported data. The CPU test uses a small synthetic batch to check execution only.

## Proof scope

The archived receipt covers 441 declarations and gives file hashes. The verification script checks that these hashes still match. To execute the Lean kernel and audit again, follow the [Lean instructions](../formal/README.md). The correspondence ledger preserves original section names. In this manuscript the full theory is in `paper/appendix/theory_full.tex` and the proofs are in `paper/appendix/proofs_full.tex`. Neither the kernel audit nor a correspondence table validates experimental assumptions.

