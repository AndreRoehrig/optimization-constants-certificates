# Reproducing the perfect-power gap proof

The main statement [`PerfectPowerGaps.exact_sequence`](lean/PerfectPowerGaps.lean) takes no hypotheses. It uses `Nat.nth` to list a set of natural numbers in increasing order, starting with index zero. The [sequence lemmas](lean/PerfectPowerGaps/Sequence.lean) prove strict increase, equality of the range with the set of perfect powers, and agreement of adjacent terms with the least-successor definition. The same root file states the result for the restricted lower limit, Pillai's conclusion, the small-pair theorem and eventual Pell adjacency.

The [verification transcript](checks/lean.txt) records the axiom audit and two external kernel checks. NanoDa accepted all 135,677 declarations it counted. A second checker, con-ron in verified mode, accepted the same export. The two programs count declarations differently. I ran all checks locally.

## Inputs

- [Lean 4.34.1](lean/lean-toolchain) and [Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). All nine package revisions are pinned in the [manifest](lean/lake-manifest.json).
- [Project 11, archived by Andrew Sutherland](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html). The [fetch script](checks/fetch_abc.py) verifies the SHA-256 digests of parts 10 and 11 against pinned values from the [published list](https://math.mit.edu/~drew/alpoge-anon-claude/source/tarballs.sha256). It copies just the 2,511 unmodified Lean modules needed for rational abc, totaling 324,565 lines. The source archive is external to this repository.
- The theorem imported from `Statements.AbcInequalityRationalsProved` is `w072955.w765667 : AbcInequalityRationals.Statement`. See [the original verification report and exports](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved). The [bridge](lean/PerfectPowerGaps/Bridge.lean) uses the specific step sizes and constants in that statement. The definition of the radical is the product of the distinct prime factors in both formalizations.

## Full build

Use a clean checkout, Lean with Lake, Git, uv and Python 3.10 or later. Begin in the directory containing this file. Downloading Mathlib's cache and compiling the upstream proof require substantial disk space and time. The supplied [build script](checks/build.py) limits concurrency to two single-threaded upstream compiler processes by default. Use `--jobs 1` for a sequential run. Keep the `lean/vendor` directory and build products local.

```sh
uv run --no-project checks/fetch_abc.py
cd lean
lake exe cache get
lake env uv run --no-project ../checks/build.py --jobs 2
cd ..
```

For an offline source fetch, add `--archives DIRECTORY` to the first command. The directory must contain `Arithmetic_part10of14.tar.gz` and `Arithmetic_part11of14.tar.gz`. Lean and its package cache must also be present locally for an offline build.

The script runs the Lean compiler directly, first on the upstream proof and then on the files in this package. It writes to `lean/.lake/replay` and rebuilds the selected modules on each run. The root prints the axioms of all six named results. Check that only `propext`, `Classical.choice` and `Quot.sound` occur. A standard `lake build PerfectPowerGaps` in `lean/` after the fetch and cache steps builds the same sources in Lake's usual output directory.

## Shorter check of the reduction

With the pinned Mathlib cache installed, the following command checks the upper bound, reduction from abc, passage to the sequence and structural arguments. It skips the upstream proof and the final specialization.

```sh
cd lean
lake env uv run --no-project ../checks/build.py --core-only
cd ..
```

The two endpoints to inspect here are `exponent_le` in [Upper.lean](lean/PerfectPowerGaps/Upper.lean) and `exact_of_abc` in [Lower.lean](lean/PerfectPowerGaps/Lower.lean). The latter takes [`AbcInput`](lean/PerfectPowerGaps/Reduction.lean) explicitly.

## Independent kernel checks

After the full direct build, use [lean4export v4.34.0](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680) built with Lean 4.34.1 and the `nanoda_bin` 0.4.17 and `con-ron` binaries from [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). Put the three executables on the search path. Keep Lean 4.34.1 active for the export. The export includes the proofs and their transitive dependencies, including rational abc. Allow several gigabytes for the uncompressed file. The [NanoDa configuration](checks/nanoda.json) treats any axiom outside the three listed above as an error.

```sh
cd lean
lake env bash -ec '
  export LEAN_PATH="$PWD/.lake/replay:$LEAN_PATH"
  lean4export PerfectPowerGaps -- \
    PerfectPowerGaps.exact_sequence PerfectPowerGaps.exact_exponent \
    PerfectPowerGaps.exponent_le PerfectPowerGaps.pillai \
    PerfectPowerGaps.small_pairs PerfectPowerGaps.pell_consecutive \
    > .lake/gaps.ndjson
'
nanoda_bin ../checks/nanoda.json < .lake/gaps.ndjson
con-ron --verified --jobs=7 --progress=25000 .lake/gaps.ndjson
cd ..
```

## Integer checks and diagram

These checks use only the Python standard library. In Bash, from the directory containing this file, run

```sh
set -o pipefail
uv run --no-project checks/verify.py | diff -u checks/expected.txt -
uv run --no-project checks/diagram.py
```

[The integer checker](checks/verify.py) enumerates powers by repeated multiplication and independently finds the next power by binary searches over the possible bases at each exponent. It checks all 102,229 consecutive pairs up to $10^{10}$, including 1,733 noncoprime pairs, and tests the radical inequality for every presentation of the endpoints. It checks 100 instances of the historical polynomial identity, 200 Pell pairs and the actual successors for the first 32 pairs. See the [expected output](checks/expected.txt). These finite tests cannot establish a lower limit.

[The diagram generator](checks/diagram.py) uses the same integer operations to draw [the first and third Pell pairs](pell-gaps.svg). The examples use separate horizontal scales.
