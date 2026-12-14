# Replaying the C101a proof

[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026 · [Written proof](../README.md)

Start with [Bound.lean](Bound.lean). It has three public statements.

| Theorem | What it checks |
| --- | --- |
| `Balanced200.missing` | On any finite vertex type of size $`r^2+1`$, each coloring of unordered pairs of distinct vertices by $r$ colors misses a color on some set of $r+1$ vertices whenever $`r\ge 200\,000`$. |
| `Balanced200.colors` | With vertices numbered and edges written in increasing order, that set has at most $r-1$ distinct colors. |
| `Balanced200.cutoff` | The least uniform threshold among integers at least three exists and is at most $`200\,000`$. |

Each statement is independent of the choice of parameter case. None assumes any graph or optimization lemma as a hypothesis.

## Build from source

Use the [pinned Lean toolchain](lean-toolchain) (Lean 4.36.0), Lake, Git and Python 3 via uv. The [Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. Run the commands from this directory. The first command downloads the [pinned source archive](https://github.com/Robby955/erdos-617-fixed-cases/tree/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000/Cutoff298) and checks the SHA-256 of each input before use.

```sh
uv run --offline --no-project python prepare.py
sha256sum -c --quiet generated.sha256
lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Data.Sym.Sym2
lake build Bound
lake env lean Bound.lean
```

For an offline replay with the dependencies already cached, pass the path to a checkout's `cutoff-2980000/Cutoff298` directory to [prepare.py](prepare.py) and omit the cache download. The `--offline` flag applies to uv. The default source download in the script itself needs network access.

For a machine with limited RAM, build the main argument and then the parameter cases in pairs before running `lake build Bound`. I used this order for the local replay.

```bash
export LEAN_NUM_THREADS=3
lake build +New617.Pair
for ((i=1; i<=18; i+=2)); do
  lake build "+New617.Table$i" "+New617.Table$((i+1))" || exit 1
done
lake build Bound
lake env lean Bound.lean
```

The three `#print axioms` commands should report only `[propext, Classical.choice, Quot.sound]`. The proof uses no native decision procedure or extra axioms. For a further local kernel replay, run `lake env bash check.sh`. The [script](check.sh) invokes Lean’s checker separately for each module against its imports. These are local checks. Independent review remains open.

## Proof map

| Part of the written proof | Where to look |
| --- | --- |
| 1–2. Pivots and the joint Turán estimate | [Bound](Bound.lean) constructs the model from the coloring. [Weighted](New617/Weighted.lean) proves the estimate by finite induction on the cliques. |
| 3. Deficit ranks and assigned doubles | [Rank](New617/Rank.lean), [Selector](New617/Selector.lean), [Sparse](New617/Sparse.lean) and [Frame](New617/Frame.lean) select a case and form the light rows. |
| 4. Fractional matching | [Flow](New617/Flow.lean) proves a sufficient condition using ordered prefixes. [Loads](New617/Loads.lean) proves the capacity bounds. [Route](New617/Route.lean) normalizes the retained weights. |
| 5. Pair costs and the partition | [Choice](New617/Choice.lean), [Algebra](New617/Algebra.lean), [Pivots](New617/Pivots.lean) and [Penalty](New617/Penalty.lean) implement finite averaging and deletion. [Energy](New617/Energy.lean) and [Base](New617/Base.lean) bound the excess and apply the [partition lemma](../partition.md). |
| 6. Credits | [Arrival](New617/Arrival.lean) controls the sizes of the parts and the mass of outside arrivals. |
| 7. Prescribed vertices | [Special](New617/Special.lean), [Fee](New617/Fee.lean), [Sampling](New617/Sampling.lean) and [Extend](New617/Extend.lean) bound the joint cost of choosing the remaining vertices. [Tests](New617/Tests.lean) interpolates the numerical tests. |
| 8. Final contradiction | [Single](New617/Single.lean) excludes one large deficit. [Pair](New617/Pair.lean) excludes the low-credit pair and applies [Close](New617/Close.lean). |

The paper counts missing pairs once. The Lean definitions `Model.W` and `rect` sum over ordered pairs, so the corresponding undirected pair costs include a factor of one half.

## Inputs, generation and attribution

[Config](New617/Config.lean) gives each case a list of inequalities. [generate.py](generate.py) converts [cases.txt](../cases.txt) to explicit rational witnesses, rounding auxiliary upper bounds outwards at twelve decimal places. Each generated `Table` module proves its inequalities by exact arithmetic. The generated tables and selector are included. To reproduce them, run `uv run --offline --no-project python generate.py` and then `git diff --exit-code -- New617`. Neither Python arithmetic check is a premise of the Lean theorem.

This work builds on [Robert Sneiderman’s Lean proof](https://github.com/Robby955/erdos-617-fixed-cases/tree/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000) of the earlier cutoff. [prepare.py](prepare.py) reads 26 [hash-pinned source files](inputs.sha256) from that revision. It reuses graph, pivot and accounting lemmas, changes the constants in the partition argument, and extracts and adapts parts of the assignment, arrival, blocking and edge enumeration proofs. The resulting sources are built locally under `Cutoff298/`. [generated.sha256](generated.sha256) identifies the exact generated files. The earlier cutoff theorem and its numerical cases are not imported.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
