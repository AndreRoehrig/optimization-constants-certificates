# A joint 36-point and 28-point upper bound for planar sets avoiding a unit equilateral triangle

**André Röhrig · 13 December 2026 · Unrefereed · Lean 4.36.0**

For every Lebesgue-measurable subset of the plane that contains no three points at pairwise distance one, the upper Banach density is bounded by the same algebraic number. In particular, the supremum over these sets satisfies

$$
C_{100a}<\frac{547646912173}{10^{12}}=0.547646912173.
$$

The theorem concerns axis-parallel squares at arbitrary positions. The number $1/2$ remains the conjectured optimum. The previous bound in [PR #774](https://github.com/teorth/optimizationproblems/pull/774) was $0.5494172$. The improvement comes from comparing which patterns occur in the two configurations before bounding their scores.

## How the extra triangles arise

Reflecting my 25-point configuration across the line through sites 6 and 10 produces a second copy. The copies share 14 sites. Their union has 36 sites and 48 unit triangles. Eight of those triangles need both copies. For example, the gold triangle joins site 0 from the original, shared site 1 and reflected site 33.

![Reflection across the vertical line through sites 6 and 10. The 36-site graph has 104 unit edges. The inset isolates the unit triangle on sites 0, 1 and 33.](reflection.svg)

For G. Du's 19-point configuration I used a half-turn about the midpoint of sites 0 and 2. The copies share ten sites. Six of the 30 unit triangles in the union need both copies, including the triangle through sites 1, 9 and 24.

![Half-turn of the 19 sites around the purple center. The 28-site graph has 77 unit edges. The inset isolates sites 1, 9 and 24.](half-turn.svg)

In both diagrams, the thin gray segments are unit distances. The symbols indicate which copy contains each site. Only numbered points count as sites. The purple marks show the reflection axis or the center of rotation.

## Why the two configurations help each other

I found 80 correspondences between the two starting configurations. Two of them involve eleven sites. Here is one, with zero-based labels from the [25-point data](../unit-equilateral-density-25/C100a/certificate.txt) and [19-point data](https://github.com/math-optimization-problems/c100a-unit-equilateral-triangle-density/blob/daec52a64fc1e4d487759c9a8457801e6a407dfa/upper-bound-lean/C100a/CombData.lean), before reordering for Lean.

| View | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| My 25 sites | 0 | 2 | 4 | 9 | 10 | 11 | 12 | 14 | 15 | 21 | 24 |
| Du's 19 sites | 12 | 3 | 16 | 17 | 8 | 18 | 15 | 4 | 2 | 6 | 9 |

All 55 pairwise distances agree. On a periodic painting, choose a uniform translation modulo the period lattice and a uniform orthogonal transformation, including reflections. Congruent ordered lists then have the same distribution of painted and empty sites. For any function of the eleven bits I can add its value to one score and subtract it from the other without changing the expected sum. The maximizing words can differ, so these transfers can reduce the sum of the two maxima. The proof only uses equality in distribution.

### Two examples on a half-painted plane

Here the colors indicate paint. The green bands are alternate half-open strips of width $\sqrt{3}/2$, so the painting covers exactly half the plane. I aligned the two lists by a rigid motion so that matching sites occupy the same positions. In the first example, site 0 on the left matches site 12 on the right. Both are painted, as are five other sites in each panel.

![First eleven-site match on stripes. Six dots are painted. The two contributions are minus and plus 336,278,533.](match-1.svg)

In the second match only four of the eleven sites are painted. The plane still has density $1/2$. In both examples the two signed numbers are contributions from one transfer table. They cancel here because the placements are aligned. For general placements, the proof uses cancellation **on average**.

![Second eleven-site match. Four sites are painted. The two contributions are minus and plus 1,135,178,881.](match-2.svg)

## What to inspect

| File | Result |
| --- | --- |
| [Result.lean](C100a/Result.lean) | `set_density_strict` for each set and `triangle_density_strict` for the supremum |
| [Square.lean](C100a/Square.lean) | `Plane` is the real coordinate plane. `Avoids` uses the complex norm for Euclidean distances. |
| [Banach.lean](C100a/Banach.lean) | The density is the limit superior of the supremum of occupied area fractions over translated closed squares. `NullMeasurableSet` allows Lebesgue-measurable sets. |
| [Spectrum.lean](C100a/Spectrum.lean) | `cutoff_bracket` proves the rational bracket around the common algebraic upper bound. |
| [Audit.lean](tests/Audit.lean) | Expanded statement tests and the list of allowed axioms |
| [Axiom report](reports/axioms.log) | Elaborated statements and trust checks |

## Trust boundary

This is a Lean 4.36.0 proof with two `native_decide` checks. The abstract theorems proving the correctness of the checkers and the passage to upper Banach density use only the standard Lean axioms. The final theorem additionally trusts Lean's compiler and runtime for two explicit Boolean computations.

1. [Checked.lean](C100a/Checked.lean) computes the entire finite certificate, including geometric congruences, both joint score bounds and the aggregation of the weights.
2. [CheckedAxis.lean](C100a/CheckedAxis.lean) checks the radial lower bound with integer arithmetic. The finite theorem uses exactly the same list of weights.

The audit checks the transitive axioms against an allowlist. The kernel replay checks the proof terms and leaves those two computational assumptions in place. There are no proof placeholders or project-defined axioms. The Lean build needs no optimizer, Python process, external interval arithmetic package or C++ verifier. Independent mathematical review remains open.

## Reproduction

The package includes all five input files, the Lean sources and the pinned Lake manifest. With elan, Git, Bash and GNU coreutils installed, run the following commands from this directory. The first Lake command downloads the Mathlib cache for the imports.

```sh
export LEAN_NUM_THREADS=2
lake exe cache get $(awk '/^public import Mathlib[.]/{print $3}' C100a/*.lean | sort -u)
bash verify.sh
```

The script checks the source and input hashes, builds the project, checks the exact statements and axioms, runs eight small positive and negative examples, and replays each declaration-bearing module through `leanchecker`. The [clean build log](reports/clean.log) records a run with the pinned toolchain and a pre-existing dependency cache.

The [finite diagnostic](TestFinite.lean) and [radial diagnostic](TestRadial.lean) expose the stages of the calculations for debugging. They are optional. The statements in Result.lean require both computations inside Lean.

The [module replay](reports/kernel.log) covers all 29 declaration-bearing modules. The [input check](reports/witness.log) compares every byte of the five data files with a fresh export from the [original compressed JSON certificate](joint-36-28.json.gz), SHA-256 `8123926961d1329047f5b441d38f4278def2168de4eff4ebdaf932d0481849ed`. The JSON preserves the search coefficients and pattern tables for reference. Entries of type `XD` under `shared` give the 80 correspondences. Lean checks the five text files directly. The proof does not rely on the export procedure.

### Reproducing the figures

Run `uv run --no-project draw_figures.py` in this directory to regenerate the five SVG files. The [drawing script](draw_figures.py) uses only the Python standard library. It checks the unit distances, triangle penalties and both sets of 55 matching distances with integer arithmetic. The stripe examples use rows 0 and 1 of `shared` in the JSON, with the first site as the least significant bit. The two patterns select table entries 219 and 282. The graphics are independent of the Lean build.

## The joint certificate

Write one binary variable for each site. The score is a polynomial in these variables. It includes single sites, pairs, penalties on fully painted unit triangles and signed differences of monomials on congruent lists. A monomial is the indicator that all its sites are painted.

The first 36 labels describe two copies of the original 25-site probe reflected across a common line. The next 28 describe two copies of G. Du's 19-site probe related by a half-turn. They are placed in one 64-label probe to allow transfers between the two groups. Restrictions on an individual group's bits remain sufficient for the finite check. Cross-group unit triangles need no special assumption. Ignoring any such extra restrictions only enlarges the set of assignments that must be checked.

The transfer tables were expanded into monomials by Boolean Möbius inversion. [base.txt](C100a/base.txt) gives the coordinates, single and pair terms, triangle penalties, and 18 auxiliary probes. [moves.txt](C100a/moves.txt) supplies the signed monomial transfers. Each row gives a multiplier index, an integer coefficient and an even-length string. The two halves identify the ordered source and target by Unicode code point minus 65. [Loader.lean](JointNative/Loader.lean) restores the multiplier, verifies the exact distance matrices, and selects the finite checker. Its cached distances are proved equal to the defining formula. [Finite.lean](C100a/Finite.lean) turns the verified scores into the stated linear combination of single and pair probabilities.

### Checking all assignments

A direct scan of every 64-bit word would be impractical. [Bridge.lean](JointNative/Bridge.lean) and [Forest.lean](JointNative/Forest.lean) prove the following reduction.

* Split off the second group after the first 36 variables. Each group's local tables in [left.txt](C100a/left.txt) and [right.txt](C100a/right.txt) provide nonnegative charges. Adding the charges gives an upper bound for the exact score. The checker constructs the polynomial of each charge from its decision tree and proves the exact value identity.
* Fix the bits shared by the two views of a group. Fourteen shared bits leave two wings of eleven bits in the first group. Ten shared bits leave two wings of nine bits in the second group.
* Split the resulting polynomial into a sum of two parts. A term still involving both wings would remain in the first part. Building its decision tree to exactly the first wing's depth would fail if such dependence survived. The proof of the split needs no separability assumption from the exporter.
* Each decision tree caches a maximum. Whole pairs of subtrees are accepted when their sum cannot exceed the cap. Otherwise the checker descends toward complete assignments. At a leaf it can stop subtracting charges when the cap is satisfied, since the omitted charges are nonnegative.

In particular, the proof covers even words containing a forbidden triangle. The score contains large negative penalties on those words. The geometric proof establishes that the expected value of each unit-triangle event is zero for an avoiding painting.

### From the finite inequality to density

[Placement.lean](C100a/Placement.lean) constructs the observation law on a square torus. [Torus.lean](C100a/Torus.lean), [Rotation.lean](C100a/Rotation.lean) and [Angle.lean](C100a/Angle.lean) prove the Parseval identity and the Bessel equation for the angular average. At density $d$ the spectral mass at zero is $d^2$ and its total mass is $d$.

The 128 radii and integer coefficients in [weights.txt](C100a/weights.txt) define $H(t)=\sum_r W_rJ_0(rt)$. [Jet.lean](C100aNative/Jet.lean) generates 36,000 polynomial pieces and checks their differential residuals, initial values and matching conditions. [Energy.lean](C100a/Energy.lean) controls accumulated error. [Endpoint.lean](C100a/Endpoint.lean) accounts for rounding the radii and evaluating the polynomials. [Axis.lean](C100a/Axis.lean) certifies the entire interval $[0,10240]$ by interpolation and the rest of the half-line using the decay estimate in [Decay.lean](C100a/Decay.lean).

The graph shows the gap $H(t)-A$ above the certified lower bound $A$. The first dip looks as if it reaches zero at this scale. The close-up shows the gap near $t=3.735$ in smaller units. These are sampled values. The Lean proof covers every real $t\ge 0$, including the gaps between samples and the tail beyond the plot.

![Gap between the Bessel sum and its lower bound for frequencies from 0 to 32. A close-up from 3.72 to 3.75 shows the first dip above zero.](spectrum.svg)

Let $F(r)$ be the probability that both sites of a randomly placed pair at distance $r$ are painted. Taking expectations in the finite inequality cancels the transfers. The triangle penalties vanish, leaving

$$
Kd+\sum_r W_r F(r)\le B.
$$

Each Fourier mode contributes its squared coefficient times the angular average $J_0(rt)$ to $F(r)$, where $t$ is the angular frequency magnitude. Write $G=H(0)$ and let $A$ be the certified lower bound on $H$. The zero mode contributes $Gd^2$ to the weighted sum, while the other modes contribute at least $A(d-d^2)$. Therefore

$$
(K+A)d+(G-A)d^2\le B.
$$

The exact coefficients in [Check.lean](C100aNative/Check.lean) are

| Quantity | Integer |
| --- | ---: |
| $K$ | 4337367578648955046593838702312924733701664 |
| $B$ | 2306387504107518887048000927816849685111522 |
| $G$ | -107776777797849476803090811421733121028464 |
| $A$ | -147880305376506040240094563287328500205416 |

Both coefficients on the left are positive. [Spectrum.lean](C100a/Spectrum.lean) proves that the positive root lies strictly between $547646912172/10^{12}$ and $547646912173/10^{12}$. [Separation.lean](C100a/Separation.lean) repeats a square of side $R$ with period $R+2$ and proves avoidance across copies. The periodic density is the occupied fraction of that square times $R^2/(R+2)^2$. Taking the supremum over translations and then the limit superior as $R$ tends to infinity gives the same root for each upper Banach density. Since the root is independent of the set, the supremum over sets is also strictly below the stated rational bound.

## Sources

This extends my [25-site calculation](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/f353cf57f84b881912e0aa52268759fd53e0c9cf/unit-equilateral-density-25), which combined results of [Ricardo Pinho](https://github.com/rpinho/c100-triangle-certificate/tree/9fc6c4c26915cf9631688fccb841da9d5d659730) and [Milo](https://github.com/milo417/optimizationproblems-certificates/tree/6d5035d1adf8526d5f754285a537f0fb05e45446/c100a), including earlier work by [Lluis Eriksson](https://github.com/lluiseriksson/equilateral-triangle-density-c100/tree/19384005f81dc6a36a0f7da86d6a802f23c615f5). See the [Pinho](PINHO-LICENSE.txt) and [Eriksson](ERIKSSON-LICENSE.txt) notices.

[G. Du's 19-site data](https://github.com/math-optimization-problems/c100a-unit-equilateral-triangle-density/tree/daec52a64fc1e4d487759c9a8457801e6a407dfa/upper-bound-lean) from [PR 774](https://github.com/teorth/optimizationproblems/pull/774) supply the second starting score. The source identifies its [CC BY-NC-SA 4.0 license](DU-LICENSE.txt). I transformed the coordinates and weights, added the half-turn copy, and optimized new transfers within and across the groups. This project does not import Du's bound as a theorem. The adapted data from Du and my modifications to those data are distributed under [CC BY-NC-SA 4.0](DU-LICENSE.txt). The [original license](https://github.com/math-optimization-problems/c100a-unit-equilateral-triangle-density/blob/daec52a64fc1e4d487759c9a8457801e6a407dfa/LICENSE) is reproduced unchanged.

## AI disclosure

I used DeepSeek V4.1 Flash 1017 in earlier project work and gpt-6.3-astra for assistance with this search, proof and verification code.
