# The exponent for commutators close to the identity is one

[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026 · [C85a in the catalogue](https://teorth.github.io/optimizationproblems/constants/85a.html)

[Read the proof](PROOF.md) · [Check the precise theorem in Lean](lean/C85/Catalogue.lean) · [Rebuild and replay](lean/README.md)

For bounded operators on an infinite-dimensional complex Hilbert space $H$, let $m_H(\varepsilon)$ be the infimum of $`\|D\|\|X\|`$ subject to $`\|DX-XD-I\|\le\varepsilon`$. I prove that the exponent in the catalogue is **exactly 1**. In fact, the limit exists.

```math
\lim_{\varepsilon\downarrow0}
\frac{\log m_H(\varepsilon)}{\log\log(1/\varepsilon)}=1.
```

The new upper bound holds for each fixed integer $K\ge1$ and all sufficiently small positive $\varepsilon$. Together with Popa's lower bound it gives

```math
\tfrac12\log(1/\varepsilon)\le m_H(\varepsilon)
\le C_K(\log(1/\varepsilon))^{1+2/K}.
```

First take $\varepsilon$ to zero with $K$ fixed. Then let $K$ grow. The constants can depend on $K$, so the stronger estimate $m_H(\varepsilon)=O(\log(1/\varepsilon))$ remains open.

## Paper and citation

[André Röhrig](https://orcid.org/0009-0003-0553-6680). *[The sharp logarithmic exponent in Popa’s commutator problem](https://doi.org/10.5281/zenodo.25203280)*. Zenodo preprint, 14 December 2026, version 1.0.0.

[Read the paper](Popa-commutators.pdf) · [BibTeX](Popa.bib) · [TeX source](https://zenodo.org/records/25203280/files/Popa-paper-source.zip) · [Lean supplement](https://zenodo.org/records/25203280/files/Popa-Lean.zip)

Theorem 1 proves that prescribing the error exactly gives the same infimum as the catalogue’s inequality constraint. It then proves the limit above. The accompanying supplement treats arbitrary Hilbert-space universes. Its six statements include `Popa.equal_costs` and `Popa.exponent`.

The PDF here matches the Zenodo copy. The paper and its TeX source carry [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The archived Lean supplement carries Apache-2.0.

## Why the upper exponent approaches one

In Tao's block matrices the error can be confined to a single corner. The cost of reducing that error depends on the growth of the matrix coefficients. I control this growth by arranging that two diagonal series agree through order $K+1$ after adding the required quadratic term to one side.

![The return from depth j closes a cycle of length j+1. A vertex on one arm is the center of a block in the other partition.](cycles.svg)

Each return edge controls one new order without disturbing earlier orders. Sharing the correction among sufficiently many arms limits the effect on every other vertex to half its size. This gives a contraction even though each vertex belongs to two blocks. [Sections 3 and 4](PROOF.md#3-two-partitions-and-a-common-diagonal) give the construction.

## Verification

- The [Lean project](lean) proves the upper estimate, Popa's lower bound and the limit. The [expanded theorem](lean/C85/Catalogue.lean) states the catalogue equality directly in terms of bounded operators and their norms. The [local replay log](lean/REPLAY.txt) records the module checks and axiom reports. [Will Kirschenman](https://github.com/teorth/optimizationproblems/pull/803#issuecomment-7702779194) independently replayed the 19 modules at [`ebea777`](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/ebea777ed1aff946e2c7b3fcf922447d9355e315/commutator-exponent-one/lean) and checked the catalogue statement. His report predates the six-statement supplement.
- The [arithmetic checks](checks.py) test the cycle identities and the final block matrices over two prime fields. These finite tests keep the boundary terms. The infinite construction and its norm estimates are proved in Lean.
- The [diagram source](draw.py) generates the SVG with no external assets. Run the following from this directory to repeat the tests and regenerate the figure. Both scripts use only the Python standard library.

```sh
uv run --no-project checks.py
uv run --no-project draw.py
```

The [proof](PROOF.md#context-and-checks) gives the background and references. The Lean development adapts block and Hilbert-space lemmas from [Jacob (@Jac0xb)](https://github.com/Jac0xb/c85a-norm-bound-lean/tree/7c12274da164abad86083eacdfd0a8f87063189d).

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
