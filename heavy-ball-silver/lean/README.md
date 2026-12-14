# Checking the exact C35b theorem

[André Röhrig](https://github.com/AndreRoehrig) · [Paper](../silver.pdf) · [Figures and examples](../README.md)

The [last theorem](C35b/Exact.lean) has no hypotheses.

```lean
theorem exact_exponent : exponent = Real.log (1+√2) / Real.log 2 :=
  Bend.exact_of_local local_estimate
```

The namespace is `C35b`. [Problem.lean](C35b/Problem.lean) defines `Step`, `advance`, `run`, `Problem`, `gap`, `worst`, `error` and `exponent`. The unbounded dimension is a positive natural number. The gradient is a function with a `HasGradientAt` proof at every point, and [Smooth.lean](C35b/Smooth.lean) separately requires convexity on the entire space and a 1-Lipschitz gradient. The infimum over schedules is taken outside the supremum over instances. Section 1 of the paper numbers its updates from zero. The retention formulas in Lean number the same steps from one, with both versions numbering the initial state zero.

## Build and inspect

Use [Lean 4.36.0](lean-toolchain) and Lake with Git. The [manifest](lake-manifest.json) pins Mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and fixes its dependencies. From this folder, with Bash and the pinned toolchain available, run

```bash
export LEAN_NUM_THREADS=3
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' C35b/*.lean | sort -u)
lake build C35b
lake env lean C35b.lean
lake env bash check.sh
```

The cache command downloads dependencies. It can be skipped when their compiled artifacts are already present. The build may emit Lean module-system migration warnings for imports. [C35b.lean](C35b.lean) imports the proof and prints the theorem and its axiom dependencies. The expected final line is

```text
'C35b.exact_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[check.sh](check.sh) uses Lean’s `leanchecker` to replay each of the 61 proof modules in a separate process against its imports. The root file has no declarations and is run through Lean at the end. A bare `leanchecker C35b` selects the whole module prefix at once and crashed in my local test. The serial command above completed. This is a second local check with Lean’s own kernel. An independent third-party review is still welcome.

## Proof map

| Paper | Lean entry points |
| --- | --- |
| Section 1. Achievable rate | [Silver](C35b/Silver.lean) builds the schedule and pads every horizon. [Limit](C35b/Limit.lean) converts the two bounds into convergence of the normalized logarithm. |
| Section 2. Return times | [Wronskian](C35b/Wronskian.lean) proves the delay inequality. [Duration](C35b/Duration.lean) handles missing and clipped returns. [Potential](C35b/Potential.lean) adds the logarithmic budget. |
| Section 2. Staggered launches | [Overlap](C35b/Overlap.lean), [Separation](C35b/Separation.lean) and [Tilt](C35b/Tilt.lean) prove the sample inequalities. [Long](C35b/Long.lean) rules out short returns in a quiet window. |
| Section 2. All scales | [Sparse](C35b/Sparse.lean), [Window](C35b/Window.lean) and [Dyadic](C35b/Dyadic.lean) give `Grid.full`. |
| Section 3. One objective | [Interpolate](C35b/Interpolate.lean) constructs a smooth objective from finite data. [Frame](C35b/Frame.lean), [Field](C35b/Field.lean) and [Realize](C35b/Realize.lean) implement the three physical coordinates. [Funds](C35b/Funds.lean) bounds the speed budget. [Combine](C35b/Combine.lean) proves `Block.cost`. |
| Section 4. Checkpoints | [Rectangle](C35b/Rectangle.lean) proves the two-variable intermediate value lemma. [Turn](C35b/Turn.lean) controls a projection by an exponential potential. [Transfer](C35b/Transfer.lean) and [Bending](C35b/Bending.lean) cover arbitrary selections. |
| Section 5. Closing the bound | [Capacity](C35b/Capacity.lean) and [Padding](C35b/Padding.lean) handle weighted selection. [Accounting](C35b/Accounting.lean) derives the polynomial estimate before invoking the local bound. [Exact](C35b/Exact.lean) supplies that bound and proves the equality. |

## Adapted Lean sources

Two files incorporate parts of [Andrew Barisser’s QEDCore](https://github.com/barisser/qedcore/tree/2e57eb07bc3f5b2becb52d35bfc9cd2039405c4b) at revision `2e57eb07bc3f5b2becb52d35bfc9cd2039405c4b`, under the [included MIT license](LICENSE-QEDCore.txt).

* [Gluing.lean](C35b/Gluing.lean) adapts the silver schedule portion of [RecursiveGluing.lean](https://github.com/barisser/qedcore/blob/2e57eb07bc3f5b2becb52d35bfc9cd2039405c4b/papers/heavy-ball-acceleration/supplemental/HeavyBallPEP/RecursiveGluing.lean#L37-L256), Git blob `9f2e5735173f7e7ecd4d325cbe6270df28074ed9`.
* [Hyperbolic.lean](C35b/Hyperbolic.lean) uses the general-parameter capacity inequality from [Core.lean](https://github.com/barisser/qedcore/blob/2e57eb07bc3f5b2becb52d35bfc9cd2039405c4b/papers/heavy-ball-lower-bound/supplemental/HeavyBallLowerBound/Core.lean#L575-L1028), Git blob `959ed83eef95cfc1a1bb271cb119963b9cb0e1af`.

Both excerpts are compiled as part of the proof. No external Heavy-Ball convergence theorem is assumed.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
