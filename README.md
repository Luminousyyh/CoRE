<div align="center">
  <h1>Competitive Recursive Reasoners</h1>
  <p><strong>Learning from Competing Trajectories and Reading Out Their Answers</strong></p>
  <p>Yuhao Yao · Zhejiang University</p>
  <p><a href="paper/CoRe.pdf"><strong>Read the preprint</strong></a>　·　<a href="paper/main.tex">LaTeX</a>　·　<a href="paper/data/per_seed_results.csv">Per-seed results</a>　·　<a href="formal/">Lean proofs</a></p>
</div>

A recursive solver can reach a correct Sudoku board and lose it a few steps later. **CoRe** studies which trajectory to train, which states reach the optimizer, and when to return an answer.

![CoRe explores candidate trajectories, replays the selected branch, and reads answers from recurrent states.](paper/figures/method_candidates/A/fig.svg)

## What changes when the gradient follows the winner?

Each fine-tuning comparison starts from the same five parent checkpoints. The table reports the mean paired difference in single-chain accuracy on Sudoku-Extreme. Standard deviations describe variation across parents.

| Fine-tuning contrast | Difference | Sample SD | Positive parents |
|:--|--:|--:|--:|
| Winner replay − random chain | +35.64 pp | 16.07 | 5 / 5 |
| Winner replay − mean loss | +17.99 pp | 6.92 | 5 / 5 |

**From scratch the result is inconclusive.** The winner runs scored 88.87%, 83.79% and 51.32%. With three runs per rule, the means were 74.66% for winner replay, 70.12% for random replay and 69.29% for mean loss. Halting also changes exposure to fresh examples. Equal update counts do not ensure equal compute or equal exposure.

![Matched fine-tuning contrasts and the variation between runs from scratch.](paper/figures/fig_competition.svg)

## Reproduce the checks

Run these commands from the repository root in a fresh Python 3.12 environment. The first check uses only the standard library.

```sh
python -m experiments.verify
python -m pip install -r requirements.txt
python paper/scripts/build_numbers.py
python paper/scripts/draw_data_figures.py
python paper/build.py
```

The last step requires pdfLaTeX and BibTeX. The preprint already includes the compiled figures, so a TeX-only rebuild can skip the data steps. Figure typography can vary with installed fonts.

To run a forward and backward pass on a **synthetic CPU batch** using the three competing gradient rules, install PyTorch for your platform, then run

```sh
python -m pip install -r experiments/requirements.txt
python -m experiments.smoke
```

The smoke test checks finite nonzero gradients and exact repetition of the fixed-seed winner selection and loss. It does not reproduce the training runs. See [experiment scope and provenance](experiments/README.md).

## Where to look

| Question | Entry point |
|:---|:---|
| How is a candidate selected and replayed? | [Pool](crrm_lab/models.py) · [underlying model](repairs/xrrm_paper_protocol_v2/model.py) |
| Which examples stay in the batch? | [Refill](crrm_lab/refill.py) · [specifications](crrm_lab/specs.py) |
| Which answer is returned? | [Readout](crrm_lab/readout.py) · [scoring](crrm_lab/scoring.py) |
| Where are the reported contrasts? | [Paired audit](paper/data/audit_20261108/) · [from-scratch audit](paper/data/audit_20261116/) |
| What does the formal argument cover? | [Correspondence ledger](formal/coverage.md) · [archived audit](formal/verification/receipt.json) |

This repository accompanies a **preprint**. The empirical results apply to the specific evaluation protocols in the paper. The solver has no demonstrated latency advantage. The local objective assumes frozen prefixes and sampling laws. The Lean declarations concern mathematical statements under explicit assumptions.

## Citation

```bibtex
@misc{yao2026core,
  title  = {Competitive Recursive Reasoners: Learning from Competing Trajectories and Reading Out Their Answers},
  author = {Yao, Yuhao},
  year   = {2026},
  note   = {Preprint},
  url    = {https://github.com/Luminousyyh/CoRE}
}
```

**Contact** · [Yuhao Yao](mailto:yaoyuhao03@zju.edu.cn) · Zhejiang University

Selected TinyRecursiveModels source files retain their [original MIT license](third_party/TinyRecursiveModels/LICENSE). Template files retain their original notices. No additional license is granted for other material by this release.

