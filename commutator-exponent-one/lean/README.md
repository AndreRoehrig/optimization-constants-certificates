# Replaying the proof of C85a

[Expanded statement](C85/Catalogue.lean) · [Written proof](../PROOF.md) · [Local replay output](REPLAY.txt)

The theorem `C85.catalogue_equality` states the limsup formula with the infimum, operator composition, identity and operator norms written out. The hypotheses are a complete complex inner product space and `¬ Module.Finite ℂ H`. There is no separability assumption. The operator type `H →L[ℂ] H` consists of bounded complex-linear endomorphisms.

## Build and check

Use Lean and Lake via elan. Run the following in this directory. [lean-toolchain](lean-toolchain) selects Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib at [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and records the other dependencies.

```sh
export LEAN_NUM_THREADS=3
lake exe cache get $(awk '/^public import Mathlib[.]/{print $3}' C85/*.lean | sort -u)
lake build C85
lake env bash replay.sh
```

The first Lake command obtains cached dependencies for the imported Mathlib modules. A full `lake exe cache get` also works. The build compiles the local proofs. The [replay script](replay.sh) calls Lean's `leanchecker` on each of the 19 modules in [C85](C85) in sequence. For each module the kernel rechecks its declarations starting from its imports. The root [C85.lean](C85.lean) only imports the result and prints the expanded type and the axiom reports.

The four reports should each list only `[propext, Classical.choice, Quot.sound]`. The [recorded run](REPLAY.txt) used a clean build of the project with cached dependencies. It is an automated local check with Lean's own kernel. [Will Kirschenman reported a separate replay and comparison](https://github.com/teorth/optimizationproblems/pull/803#issuecomment-7702779194) for the 19 modules at `ebea777`. The [paper and its Lean supplement](https://doi.org/10.5281/zenodo.25203280) also cover prescribed errors and arbitrary universes.

## What to inspect

| Statement | Where to look |
| --- | --- |
| `C85.catalogue_equality` expresses the catalogue limsup directly. | [Catalogue.lean](C85/Catalogue.lean) |
| `C85.exponent_limit` proves convergence to one. The lemma `sandwich` checks positivity, feasibility and both bounds for the infimum. | [Limit.lean](C85/Limit.lean) |
| `C85.popa` proves the lower bound for each feasible pair. | [Lower.lean](C85/Lower.lean) |
| `C85.quantitative` constructs the operators with a constant depending only on the chosen order. | [Quantitative.lean](C85/Quantitative.lean) |

For the last theorem, fix $K\ge1$. There is $A\ge1$ such that for every allowed $H$, every integer $n\ge2$ and every real $p\ge1$ with $n\le p^K$, the construction gives

```math
\|DX-XD-I\|\le A n p^2 2^{-n},\qquad \|D\|\|X\|\le A n p^2.
```

In [Limit.lean](C85/Limit.lean) the choice $p=\exp((\log n)/K)$ gives the power $1+2/K$. The proof takes the limit at fixed $K$ before using arbitrarily large $K$.

## Where the construction lives

1. [Normal](C85/Normal.lean) recursively diagonalizes one finite block and bounds the coefficients.
2. [Arms](C85/Arms.lean) and [Change](C85/Change.lean) compute the first coefficient affected by a return edge. [Match](C85/Match.lean) and [Family](C85/Family.lean) solve the simultaneous correction problem on the two partitions.
3. [Basis](C85/Basis.lean), [Lift](C85/Lift.lean) and [Reduction](C85/Reduction.lean) turn the families into operators on the Hilbert space.
4. [Series](C85/Series.lean), [Flow](C85/Flow.lean), [Growth](C85/Growth.lean) and [Gauge](C85/Gauge.lean) construct the change of basis and control coefficient growth. The diagonal factor uses a recurrence equivalent to the exponential in the written proof.
5. [Rows](C85/Rows.lean) gives the cancellations in Tao's final column. [Bounds](C85/Bounds.lean) and [Quantitative](C85/Quantitative.lean) control the remaining corner, the similarity and the product of the operator norms.

## Reused material

[Template.lean](C85/Template.lean) adapts parts of `Basic`, `IncidenceBound`, `MatrixTemplate`, `MatrixCollapse` and `HilbertCuntz` from [Jacob (@Jac0xb), c85a-norm-bound-lean](https://github.com/Jac0xb/c85a-norm-bound-lean/tree/7c12274da164abad86083eacdfd0a8f87063189d), under the [Apache 2.0 license](LICENSE-Jac0xb). It retains definitions, block matrix identities, norm estimates and Hilbert-space identifications, combines the excerpts and updates them for Lean 4.36. The earlier exponent-three solver and its rescaling are omitted.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
