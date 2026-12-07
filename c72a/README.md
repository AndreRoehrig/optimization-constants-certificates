# Checking the squarefree Pólya–Vinogradov constant

The theorem to check is **C72a.exact_value**. It states that both parity constants and their maximum equal zero. [Lean theorem](C72a.lean) · [Catalogue definitions](C72a/Catalogue.lean) · [Typeset proof](Proof.pdf)

## Full replay

From this directory, with the pinned Lean 4.34.1 toolchain available, run

~~~sh
lake exe cache get
lake build C72a
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v C72a
~~~

On 7 December 2026 the pinned analytic library built from source against the mathlib release cache. The audit reported only `propext`, `Classical.choice` and `Quot.sound` for both the analytic estimate and `C72a.exact_value`. The kernel checker then replayed all four C72a modules. [Local verification transcript](audit.txt)

The first build compiles a zero-free half-plane for Dirichlet L-functions and can take several hours. The toolchain and dependency revisions are pinned. [Analytic theorem in v4.1.0](https://github.com/anaxia-research/Breakthrough-problems-3/blob/33170ae4cbb98667344ddfac65ec95aca77f8cd8/lean/Vinogradov/PV/Main.lean#L522) · [Authors’ axiom report](https://github.com/anaxia-research/Breakthrough-problems-3/blob/33170ae4cbb98667344ddfac65ec95aca77f8cd8/lean/axioms.txt)

## Shorter check

After fetching the mathlib cache, these targets use mathlib alone. They prove the passage from the analytic estimate to the exact infima, as well as the finite inequality for general bounded test sequences.

~~~sh
lake build +C72a.Catalogue:olean +C72a.Dilation:olean
lake env leanchecker C72a.Catalogue C72a.PrimeVariance C72a.Dilation
~~~
