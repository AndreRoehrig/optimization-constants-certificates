# A 219-position construction for the Heilbronn triangle problem

**[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026**

For every sufficiently large $n$, there are $n$ distinct points in the closed unit square such that every triangle on three of them has area at least

$$
c n^{-2+1/6549}
$$

for a constant $c>0$ independent of $n$. The same assertion holds for every rational saving $0\le\eta<1/6548$, with a constant that may depend on $\eta$.

[Read the proof](PROOF.md) · [Lean entrypoint](Submission.lean) · [Digit design](Submission/DigitDesign.lean) · [Exact arithmetic checks](verify.py)

## Main idea

[Max Petersen](https://github.com/mvp593) places a crucial determinant coefficient at degree 539 in his [540-position construction](https://github.com/mvp593/math/tree/08f8194adef63b14960e46499d0add01613c1916). I reordered the low digits and shifted the ordinary parts of the three rows by 0, 38 and 1. Terms using the control in the second row have degree at most $72+145=217$. Degree 218 is therefore available for the norm identity. The resulting window has 219 positions, including zero.

![The highest degree with the row 2 control is 217. At degree 218 the 576 ordinary products are the only candidates.](figures/degree-218.svg)

Each teal tick marks a possible degree in one row. A product picks one term from each row and adds their degrees. The table counts such choices for one ordering of the three columns, before signs and cancellations. [Section 2 of the proof](PROOF.md#2-the-determinant-coefficient) shows why the surviving sum is nonzero for distinct labels.

This changes the limiting exponent saving from $1/16178$ to $1/6548$, a factor of about 2.47. The comparison concerns the power of $n$. The construction gives no useful finite-size ratio or exact value for the optimal exponent.

## How the points reach the square

An integer column $(u,v,w)$ gives the point $(u/w,v/w)$. In this example, $A=(2,2,10)$ and $A'=(3,3,15)$ sit on the same ray and project to $(1/5,1/5)$. The other two columns are $B=(9,3,12)$ and $C=(3,9,12)$. The left panel cuts the rays at height 10. The right panel rescales that cross-section to the unit square.

![The rays through A and A′ coincide. Dividing by height gives three points forming a triangle of area 3/20.](figures/projection.svg)

The determinant of the columns $A,B,C$ is 432. Dividing by twice the product of the heights gives $432/(2\cdot10\cdot12\cdot12)=3/20$. The proof separately counts coincident projections and small triangles on three distinct points.

## Why deletion helps

Here is a second example, with a cutoff of $1/40$. Among the 20 triangles on six points, only $BEP$ and $ADP$ fall below the cutoff. Their areas are $13/800$ and $14/800$. Removing their common vertex $P$ eliminates both. The smallest remaining triangle is $ABC$.

![The only two triangles below 1/40 share P. Deleting P leaves five points with minimum triangle area 1/20.](figures/deletion.svg)

Both geometry examples illustrate individual steps. The theorem uses a probabilistic existence argument. It bounds the expected number of bad pairs and triples in a sample of $2m$ columns by less than $m$, so some sample leaves at least $m$ good points after deletion.

## What Lean proves

| Declaration | Statement |
| --- | --- |
| [`Race.bound`](Submission.lean) | The [Big O Speedrun target](Submission/HeilbronnStatement.lean) with the fixed rational saving $1/6549$. |
| [`Heilbronn.Giraudin.giraudin_bound_of_lt`](Submission/GiraudinFamily.lean) | The same target for each rational $0\le\eta<2/13096$. |
| [`Heilbronn.savingExponent_ge`](Submission.lean) | The [real supremum](Submission/SavingExponent.lean) is at least $1/6548$. Admissibility at equality remains open. |

## Reproduce

Use the pinned Lean 4.34.1 toolchain and `lake-manifest.json`. The [verifier statement](https://github.com/bigospeedrun/verifier/blob/6a7355f28dde1ee5600bf97f3a8d8e83864f6a0e/challenges/heilbronn-triangle/VerifierStatement.lean) is preserved byte for byte. Its SHA-256 is `efc9772011b2104ba2cb51bd672e1bb974ab1a29f2384922e1c62f54307e32cb`.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
LEAN_NUM_THREADS=1 lake env leanchecker -v Submission
~~~

On a memory-limited machine, substitute `bash build-serial.sh` for `lake build` after fetching the cache. It builds the proof modules one by one. The three main theorems print the standard axiom set `[propext, Classical.choice, Quot.sound]`. The kernel replay uses the installed Lean kernel. Its success is a local check.

The first arithmetic check needs only the Python standard library. The optional second check also needs NumPy. Run each with an interpreter that has the relevant packages available.

~~~sh
uv run --no-project python verify.py
OPENBLAS_NUM_THREADS=1 uv run --no-project python verify.py --field
~~~

The first check expands all 103,680 ordinary combinations, verifies all nine trace blocks and 216 norm monomials, and recalculates the exponents using fractions. The second builds the actual polynomials in the field of 125 elements and checks all 1,953,125 ordered triples, including repeated labels. Neither calculation is an assumption in Lean.

### Reproduce the figures

Run `uv run --no-project draw_figures.py` to regenerate all three SVGs. The [drawing script](draw_figures.py) reads the degree lists from [the checker](verify.py) and checks the projection, areas and deletion example using exact arithmetic. It uses only the Python standard library. Lean runs independently of the diagrams.

## Prior work

The argument uses the [original projective construction](https://github.com/openai/math/tree/main/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026), [Ivan Blinov's work](https://github.com/littleBro/heilbronn-triangle-bounds), the [Euler team's lift-box refinement](https://github.com/canghaimeng/openai-math-improvement/tree/b3c7abea0d5e392777498816ca837eded8b85669/problems/bound-191), [David Niedbala Giraudin's composite modulus](https://hexagonmath.org/pdf/2611.00095v1), [4latte's ray counting](https://github.com/bigospeedrun/verifier/issues/350) and [Max Petersen's alternation and Lean development](https://github.com/mvp593/math/tree/08f8194adef63b14960e46499d0add01613c1916). The [proof commit](https://github.com/AndreRoehrig/optimization-constants-certificates/commit/eb90e94ba6345cd6e73921171b6883ea40ed5188) builds directly on Petersen's 540-position version. See [NOTICE](NOTICE) for software credits and the [Apache 2.0 license](LICENSE) for terms.

## AI disclosure

I used DeepSeek V4.1 Flash 1017 in earlier project work and gpt-6.3-astra for assistance with this search, proof and verification code. I also used SubQ Savant 1.4 for this project.
