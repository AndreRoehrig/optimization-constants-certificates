# Heilbronn triangle lower bound for every rational saving below 1/16178

`Submission.lean` proves `Race.bound` at `η = 2305843009213693952/37303928203059140787811`. For all sufficiently large n, there exist n points in the unit square such that every triangle has area at least `c n^(-2+η)` for a fixed `c > 0`. The theorem `Race.saving_improves` compares this rational with 1/37779. The family theorem `Heilbronn.Giraudin.giraudin_bound_of_lt` covers every rational `0 ≤ η < 1/16178`. The endpoint is open in this argument.

## Shortening the digit window

Write `V(x,y,z) = (y-x)(z-x)(z-y)`. The first two digits produce `V(x,y,z) V(x^p,y^p,z^p)`, invariant under all permutations. Hence the six determinant terms alternate the last factor alone. The alternating sum of `-6 X²Y` is `6 V(X,Y,Z)`. Taking `X=x^(p²)` and likewise for Y and Z gives six times the norm of V. The cubic trace gives the original coefficient `18 Norm(V)`.

`Submission/DigitDesign.lean` implements this monomial with four entries. The triples below list exponent, height and signed coefficient.

| Row | Options |
| --- | --- |
| 1 | `(2,0,1)` |
| 2 | `(1,1,6)` |
| 3 | `(2,0,-1)`, `(0,1,-1)` |

Only the second option in row 3 can reach total height two. The height-zero entries are preserved. The control term in row 2 cannot contribute since rows 1 and 3 together reach at most height one. `alternate_top_monomial` in `Submission/GiraudinRows.lean` proves the alternation identity.

The target position falls to `4 + 5·5 + 30·5 + 180·2 = 539`, giving a window of 540 positions. With `B ≍ r⁶`, `h = r B^539`, `q ≍ h⁶`, lift multiplicity `r³` and cutoff `τ ≍ B^539`, the sample size exponent is `γ + 32355`. The saving `2γ/(γ+32355)` tends to `1/16178` as γ increases to one.

## Credits

This work extends Max Petersen's (@mvp593) Lean formalization of David Niedbala Giraudin's [composite modulus and Frobenius digit construction](https://hexagonmath.org/pdf/2611.00095v1). It incorporates [pompompur-in's ray-partner counting improvement](https://github.com/bigospeedrun/verifier/issues/350), retaining the slab-cap mass and counting ray partners by residue classes. It reuses parts of [OpenAI's Lean development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Geometry/HeilbronnTriangle) and a coefficient bound from Ivan Blinov. See `NOTICE` for details. The problem statement is unchanged from the verifier.

## Rebuild

With the pinned Lean 4.34.1 toolchain and Mathlib revision, run

```sh
lake exe cache get
lake build
```

The entrypoint prints the transitive axiom audit for `Race.bound`.
