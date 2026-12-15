# Reproducing the perfect-power gap proof

[`PerfectPowerGaps.exact_sequence`](lean/PerfectPowerGaps.lean) has no hypotheses. It uses the increasing sequence of distinct perfect powers starting at 4. The [sequence lemmas](lean/PerfectPowerGaps/Sequence.lean) prove that the range is exactly this set and that each adjacent term is the least strictly larger perfect power. The root file also proves the equality for the restricted lower limit, Pillai’s conclusion, the small-pair theorem and eventual Pell adjacency.

## Build on Lean 4.37.0

Use [stable Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) including Lake, Git, uv, Python 3.10 or newer and `zstd`. The commands below start in the directory containing this file. I tested them on Linux. The [build driver](checks/build.py) defaults to two Lean threads. The first build needs network access, several GiB of memory, and space for Mathlib, a 260 MB download and its 2 GB expansion.

```sh
ulimit -s 131072
uv run --no-project checks/build.py
```

The [project](lean/lean-toolchain) pins Lean to 4.37.0. The [manifest](lean/lake-manifest.json) fixes [Mathlib at `6111d4c`](https://github.com/leanprover-community/mathlib4/tree/6111d4cc08ee82f5ff37ea57ea1340cbbdfad446) and eight transitive dependencies. Mathlib specified 4.37.0-rc2 at that revision. This project builds the required modules from source with **stable 4.37.0**. The build deliberately skips Mathlib’s cache for the release candidate.

To reuse a local [MIT proof export](https://math.mit.edu/~drew/alpoge-anon-claude/exports/project-11/AbcInequalityRationalsProved.solution.ndjson.zst), append `--archive /path/to/AbcInequalityRationalsProved.solution.ndjson.zst`. The same digest checks apply. After a successful full build, `lake build PerfectPowerGaps` in `lean/` can reuse the locally checked dependency.

For a quicker first pass, the following checks the seven source modules that prove the upper bound and the reduction, without fetching the abc proof. Here [`exact_of_abc`](lean/PerfectPowerGaps/Lower.lean) still takes [`AbcInput`](lean/PerfectPowerGaps/Reduction.lean) as a hypothesis.

```sh
uv run --no-project checks/build.py --core-only
```

## How the abc proof enters Lean 4.37

Alpöge, Anonymous and Claude’s [rational abc theorem](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html#AbcInequalityRationalsProved) is `w072955.w765667` in Andrew Sutherland’s archive of 12 December 2026. It was produced with Lean 4.34.1. The archive and this project use different implementations of some core types and different versions of Mathlib.

1. The [fetcher](checks/fetch_abc.py) verifies SHA-256 digests of the compressed and expanded export and the [small supplement](checks/interface.ndjson). The supplement contains 49 additional declarations, including the proof of [`integerABC`](checks/origin/IntegerAbc.lean). It references the archived theorem.
2. The [reader](lean/ReadArchive.lean) places the archived library under `Archived`. It uses an explicit list of declarations from the current `Init`, including natural numbers, division and remainder lemmas, equality, logical conjunction (`And`) and the standard axioms. It follows the dependencies of both archived theorem statements and their proofs, stopping at declarations provided by `Init`. It expands string literals in the archived library and reduces `autoParam A stx` to `A` so that Lean regenerates the same recursion rules. It rejects new axioms and unsafe or partial declarations. Lean’s `Kernel.Environment.replay` checks each addition and compares the generated constructors and recursors before the reader writes a local `IntegerAbc.olean`.
3. The [root theorem `integer_bound`](lean/PerfectPowerGaps.lean) transfers coprimality. The archived gcd divides both arguments, so it divides the current gcd. If the latter is one, the former must be one. The [bridge](lean/PerfectPowerGaps/Bridge.lean) instantiates the integer estimate at the current radical and recovers the real exponent.

For clarity, the intermediate assertion is that for each natural $n$ there is a natural $K$ such that whenever $u,v,d$ are positive, $\gcd(u,v)=1$, $u+v=w$ and $uvw$ divides some power of $d$,

```math
w^{n+1}\le K^{n+1}d^{n+2}.
```

Every prime dividing $uvw$ divides $d$, so the archived radical is at most $d$. Raising the archived abc estimate to power $n+1$ gives this inequality. Conversely $uvw$ divides a power of its radical. Substituting this radical and raising both sides to the power $1/(n+1)$ gives the exponent $1+1/(n+1)$, with the constant enlarged to at least one. All comparisons between the libraries use natural numbers.

### Optional provenance check

The **normal build uses only Lean 4.37.0**. The [supplement generator](checks/origin/ExportInterface.lean) records the additional proof terms obtained by elaborating `integerABC` in the original 4.34.1 environment. It omits declarations already supplied by MIT. Their references are resolved and checked in the combined replay. No downloaded compiled Lean module is needed.

To regenerate the supplement itself, run `bash checks/origin/regenerate.sh` in a full evidence repository checkout with the original toolchain available through elan. The [script](checks/origin/regenerate.sh) uses the earlier project configuration at `68325edfb66dd194c24def3ead466294dd788d74`, the [published sources](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and [lean4export `076e8e5`](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680). It builds the 2,511 upstream modules and compares the regenerated file byte for byte. This optional step is substantially more expensive than checking the proof terms.

## Independent checks of the complete theorem

The [transcript](checks/lean.txt) records the axioms of the integer step and all six named conclusions. Only `propext`, `Classical.choice` and `Quot.sound` occur. The following commands export the transitive proof dependencies of the conclusions, including abc, from the completed build. Use the binaries bundled with the Lean 4.37.0 Linux distribution on your PATH.

```sh
cd lean
lake env leanexport PerfectPowerGaps -- \
  PerfectPowerGaps.exact_sequence PerfectPowerGaps.exact_exponent \
  PerfectPowerGaps.exponent_le PerfectPowerGaps.pillai \
  PerfectPowerGaps.small_pairs PerfectPowerGaps.pell_consecutive \
  > .lake/gaps.ndjson
wc -c .lake/gaps.ndjson
sha256sum .lake/gaps.ndjson
nanoda_bin ../checks/nanoda.json < .lake/gaps.ndjson
con-ron --verified --jobs=5 --progress=25000 .lake/gaps.ndjson
cd ..
```

The [NanoDa configuration](checks/nanoda.json) treats any other axiom as a hard error. Both programs checked the same export. NanoDa counted 154,382 declarations and con-ron accepted 149,467 in verified mode. The programs count declarations differently.

## Integer checks and diagram

These checks use only the Python standard library. In Bash, from the directory containing this file, run

```sh
set -o pipefail
uv run --no-project checks/verify.py | diff -u checks/expected.txt -
uv run --no-project checks/diagram.py
```

[The integer checker](checks/verify.py) enumerates powers by repeated multiplication and independently finds the next power by binary searches over the possible bases at each exponent. It checks all 102,229 consecutive pairs up to $10^{10}$, including 1,733 noncoprime pairs, and tests the radical inequality for every presentation of the endpoints. It checks 100 instances of the historical polynomial identity, 200 Pell pairs and the actual successors for the first 32 pairs. See the [expected output](checks/expected.txt). These finite tests cannot establish a lower limit.

[The diagram generator](checks/diagram.py) uses the same integer operations to draw [the first and third Pell pairs](pell-gaps.svg). The examples use separate horizontal scales.
