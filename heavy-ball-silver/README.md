# The silver exponent for deterministic Heavy-Ball with bounded momentum

[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026 · [Catalogue problem C35b](https://teorth.github.io/optimizationproblems/constants/35b.html)

[Read the proof](silver.pdf) · [LaTeX source](silver.tex) · [Lean theorem](lean/C35b/Exact.lean) · [Replay the formalization](lean/README.md)

I obtain the exact minimax last-iterate exponent

```math
C_{35b}=\log_2(1+\sqrt{2})\approx 1.271553303.
```

The silver gradient descent schedule already attains this exponent. I prove the matching upper bound on the exponent by placing a lower bound on the worst-case error of **every** predetermined Heavy-Ball schedule. For every $p>C_{35b}$, some $b_p>0$ satisfies

```math
b_p T^{-p}\leq\mathcal E(T)\leq C T^{-C_{35b}}
```

for an absolute constant $C$ and all sufficiently large horizons. The result leaves room for subpolynomial differences in the error.

The dimension can be any positive integer. The function is convex with 1-Lipschitz gradient and has a minimizer within one unit of the starting point. The initial velocity is zero. Step sizes are nonnegative, and momentum can vary anywhere in $[0,1]$, including both endpoints. The schedule can depend on the horizon. Adaptive schedules, randomization and momentum above one are outside the statement.

## Why two launches help

Inside an interval where the method retains at least half of its velocity, a change of time turns each gradient evaluation into an impulse. A single coordinate may visit the same height on its way up and down. Assigning different gradients to those two visits can be impossible for a fixed objective.

![Height over time for two staggered launches, and the joint path separating nodes 20 and 81.](figures/launches.svg)

A second coordinate launched slightly later distinguishes the two visits. If scalar returns give too little speed gain, the determinant of two scalar solutions controls how much their return times can vary. That control separates the pairs of positions in the figure. It lets me increase the first coordinate’s forces while preserving the smooth convex interpolation inequalities at every ordered pair of sample points. Section 2 proves this for arbitrary nonuniform impulses.

## Returning the speed to Heavy-Ball

The two-coordinate trajectory lifts to three physical coordinates. At the end, all the velocity lies on a fresh axis. Earlier terms stay inactive as that axis moves forward, so the next transfer can start. Each term belongs to one fixed smooth convex objective chosen before the run.

![A transfer of velocity from one coordinate to another, ending just above unit speed.](figures/transfer.svg)

The figures use the middle example from [audit.py](audit.py). The increase is small but strictly positive. Many disjoint opportunities compound. The terminal error bounds the total logarithmic gain, which limits the sum of clipped step sizes on every retained interval. This is what allows the loss in the checkpoint argument to approach one.

## What has been checked

The [formal statement](lean/C35b/Exact.lean) proves the equality with no hypotheses. The [problem definition](lean/C35b/Problem.lean) takes the supremum over instances before the infimum over schedules. Lean 4.36.0 reports only `propext`, `Classical.choice` and `Quot.sound`. I rebuilt the proof with the pinned dependencies and replayed the 61 proof modules individually using Lean’s kernel checker. These are local checks. Independent review is pending.

The separate integer audit illustrates the construction on three finite grids. It compares the two original scalar returns with the modified trajectory, checks all ordered interpolation inequalities, and tests the identities for the three physical axes. Increasing the adjustment fourfold supplies a negative control on each grid.

| Scale $L$ | Nodes | Ordered pairs | Certified speed increase | First pair rejecting excessive adjustment |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 55 | 3,025 | greater than 1/20,000 | (26, 25) |
| 2 | 108 | 11,664 | greater than 1/40,000 | (51, 50) |
| 4 | 215 | 46,225 | greater than 1/80,000 | (101, 100) |

For visibility these examples use $\mu=1/32$, unit spacing, delay $3L$ and adjustment $h=1/(4096L)$. The universal proof uses much smaller constants. All 60,914 pairs in the examples pass, both original return speeds are below one in every example, and all three negative controls fail the inequality as expected.

### Reproduction

Run the following commands from this directory. Both scripts use only the Python standard library. The SVGs are generated entirely by [diagrams.py](diagrams.py) from the audit trajectories. Floating-point calculations enter only when drawing the figures.

```sh
uv run --offline --no-project python audit.py
uv run --offline --no-project python diagrams.py
```

For the paper, run `pdflatex -halt-on-error silver.tex` twice. The [Lean guide](lean/README.md) includes build commands, the dependency pins and a map from the paper to the formal proof.

## Prior work

[Altschuler and Parrilo](https://doi.org/10.1007/s10107-024-02164-2) supplied the silver schedule. The proof builds on [Ma and Zhang](https://arxiv.org/abs/2609.08656), the planar bending approach of [Ye and Liu](https://arxiv.org/abs/2609.09152), and [Andrew Barisser’s Heavy-Ball argument](https://doi.org/10.5281/zenodo.25098281), especially his velocity transfer, parameterized bending strategy and checkpoint selection. The [Lean guide](lean/README.md) identifies two MIT-licensed excerpts from [Barisser’s QEDCore](https://github.com/barisser/qedcore/tree/2e57eb07bc3f5b2becb52d35bfc9cd2039405c4b). The discrete staggered-launch estimate and its transfer into the original iteration are the central new steps.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
