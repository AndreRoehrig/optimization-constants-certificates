# Heilbronn triangle lower bound: every rational saving below `2/75556`

`Submission.lean` proves `Race.bound` at `η = 2305843009213693952/87110137202074930194211` (just below the limit `2/75556`; the previous formalized saving `4611686018427387904/714254471769520018650107` and `1/37779` are both strictly smaller) for the [Big O Speedrun Heilbronn triangle problem](https://bigospeedrun.com/other/heilbronn-triangle). There is a constant `c > 0` such that for every sufficiently large `n` there is a set of exactly `n` points in the unit square with every triangle on three distinct points having area at least `c · n^(-2+η)`. Lean checks (`Race.saving_improves`) that `1/37779` (pompompur-in #350) is strictly smaller.

`Heilbronn.Giraudin.giraudin_bound_of_lt` proves the same claim for every rational `0 ≤ η < 2/75556` (that is, `η < 1/37778`). It chooses the sample-size parameter `γ = 75555η/(2−η)`, uses the fact that the normalized deletion budget tends to zero for `γ < 1`, and interpolates at saving `2γ/(75555+γ)`. The limiting exponent itself is not claimed.

## Credits

This is a modified version of Max Petersen's (mvp593) Lean formalization of David Niedbala Giraudin's [*A composite modulus and Frobenius digits in the Heilbronn triangle construction*](https://hexagonmath.org/pdf/2611.00095v1), from mvp593/math (Apache-2.0). Almost all of the proof is theirs. It reuses parts of [OpenAI's Lean development](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Geometry/HeilbronnTriangle) and a coefficient-bound lemma from Ivan Blinov's Lean work. See `NOTICE` for source credits. `Submission/HeilbronnStatement.lean` is copied unchanged from the verifier.

## What changed

The deletion argument bounds the probability that two sampled lifts are proportional, that is, lie on one ray through the origin. Two changes sharpen this bound.

1. **Slab-cap factor.** Each lift has conditional mass exactly `1/(s·L³)`, where `s` is the slab-cap size; the earlier proof used only `1/L³`. The slab law's `q² ≤ 2000·(2h)²·s` turns the `1/s` into `8000·h²/q²`.
2. **Ray partners counted by residue classes.** Fix a sample point `z`. The other lifts on its ray are integer multiples of one direction vector, so each is fixed by its third coordinate `t`. For each latent label, `t` lies in at most 2 residue classes mod `h·q`:
   * mod `h`, the label fixes the residue of the whole point, so `t` is fixed;
   * mod `q`, the ray's residues lie on a line through 0, which meets the slab cap in at most 2 points.

   The interval `[N, 2N)` with `N = L·h·q` holds at most `L` values of `t` in each class (`GiraudinRayPartners.lean`). So one ray carries mass at most `2(L+1)/(s·L³)`, and the pair probability is at most `32000·h²/(q²·L²)`, independent of `N`.

With these, the lift multiplicity shrinks from Max Petersen's `r^3358·b^3358·q³` to `r³`. The size exponent drops from `γ + 619515/2` to `γ + 75555`, and the limit saving rises from `4/619517` to `2/75556 = 1/37778`. An intermediate version with only change 1 reached `2/158659`.

New file: `Submission/GiraudinRayPartners.lean`. Modified files: `Submission.lean` and, under `Submission/`, `GiraudinPairCount`, `GiraudinSampleLaw`, `GiraudinScales`, `GiraudinConfiguration`, `GiraudinCardinality`, `Interpolation`, `GiraudinFamily` and `EncodingIdentity`.

## Rebuild

With the pinned Lean 4.34.1 toolchain and Mathlib revision:

```sh
lake exe cache get
lake build
```

The entrypoint prints the transitive axiom audit for `Race.bound`.
