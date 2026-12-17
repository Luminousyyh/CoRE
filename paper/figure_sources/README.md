# CoRe figures

[Read the paper](../CoRe.pdf) · [Play the Sudoku example](https://luminousyyh.github.io/?v=63000ea#core-motion) · [Trace the evidence](../../experiments/README.md)

For compact multipanel layouts and trajectory diagrams we took visual inspiration from [GRAM](https://arxiv.org/pdf/2605.19376). These diagrams and plots are drawn from CoRe's methods, examples and measurements. The preprint captions give the experimental conditions.

## Regenerate

From the repository root, install the dependencies in [requirements.txt](../../requirements.txt) and run

```sh
python -m experiments.terminal_oracle
python -m experiments.check_timing
python paper/figure_sources/draw_oracle.py
python paper/figure_sources/draw_method.py
python paper/scripts/draw_data_figures.py
```

The [timing plot](draw_oracle.py) uses [enumerated counts](../../experiments/terminal_oracle.json). The [method illustration](draw_method.py) uses the recorded puzzle-0 score sequence. The [eight remaining data plots](draw_data_figures.py) read the [paper data](../data/). The finite example uses [TikZ](../figures/tikz_readout.tex). To redraw that panel, run `pdflatex -output-directory=paper/figures paper/figures/tikz_readout.tex` from the repository root. The checked-in PDF figures suffice for the manuscript build.

### 1. When can four trajectories beat eight?

Every subset of a fixed pool and the bounds under extreme score ties. [Vector PDF](../figures/fig_terminal_oracle.pdf)

![When can four trajectories beat eight?](../figures/fig_terminal_oracle.svg)

### 2. How CoRe trains and reads answers

The upper paths illustrate the training rule. The lower scores and boards come from recorded validation trajectories. [Vector PDF](../figures/fig_method.pdf)

![How CoRe trains and reads answers](../figures/fig_method.svg)

### 3. Competition across training regimes

Matched parents, separate from-scratch runs and validation history. [Vector PDF](../figures/fig_competition.pdf)

![Competition across training regimes](../figures/fig_competition.svg)

### 4. A correct board can disappear

Follow the same chain through the recorded Sudoku states. [Vector PDF](../figures/fig_readout_dynamics.pdf)

![A correct board can disappear](../figures/fig_readout_dynamics.svg)

### 5. Maze and Game-of-24

The symbolic verifier and the learned head use different information. [Vector PDF](../figures/fig_cross_task.pdf)

![Maze and Game-of-24](../figures/fig_cross_task.svg)

### 6. An index-dependent readout

The blue rings mark different choices on identical paths. [Vector PDF](../figures/tikz_readout.pdf)

![An index-dependent readout](../figures/tikz_readout.svg)

### 7. Training exposure

The number of fresh examples and the depths seen by each run. [Vector PDF](../figures/fig_training_exposure.pdf)

![Training exposure](../figures/fig_training_exposure.svg)

### 8. Parameter slices

Observed losses on two finite grids. [Vector PDF](../figures/fig_parameter_slices.pdf)

![Parameter slices](../figures/fig_parameter_slices.svg)

### 9. After a solution is reached

Trajectory projections and empirical escape rates. [Vector PDF](../figures/fig_trajectory_dwell.pdf)

![After a solution is reached](../figures/fig_trajectory_dwell.svg)

### 10. Depth and breadth

Coverage as the solver takes more steps or explores more chains. [Vector PDF](../figures/fig_depth_coverage.pdf)

![Depth and breadth](../figures/fig_depth_coverage.svg)

### 11. Readout by run

Separate runs and the evolution of the correctness selector. [Vector PDF](../figures/fig_readout_seeds.pdf)

![Readout by run](../figures/fig_readout_seeds.svg)
