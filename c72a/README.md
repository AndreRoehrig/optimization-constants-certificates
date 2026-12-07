# Checking the squarefree Pólya–Vinogradov constant

The theorem to check is **C72a.exact_value**. It states that both parity constants and their maximum equal zero. [Lean theorem](C72a.lean) · [Catalogue definitions](C72a/Catalogue.lean) · [Typeset proof](Proof.pdf)

From this directory, with the pinned Lean 4.34.1 toolchain available, run

~~~sh
lake exe cache get
lake build C72a
lake env lean -DwarningAsError=true Audit.lean
~~~

The last command reports the axioms of the imported estimate, the catalogue theorem, and the finite prime-dilation inequality. The first build compiles the proof of a zero-free half-plane for Dirichlet L-functions and can take several hours. The toolchain and dependency revisions are pinned. [Analytic theorem in v4.1.0](https://github.com/anaxia-research/Breakthrough-problems-3/blob/33170ae4cbb98667344ddfac65ec95aca77f8cd8/lean/Vinogradov/PV/Main.lean#L522) · [Authors’ axiom report](https://github.com/anaxia-research/Breakthrough-problems-3/blob/33170ae4cbb98667344ddfac65ec95aca77f8cd8/lean/axioms.txt)

For a shorter check of the contribution itself, run the following after fetching the mathlib cache. These targets use mathlib alone and prove the passage from the analytic estimate to the exact infima, as well as the finite inequality for general bounded test sequences.

~~~sh
lake build +C72a.Catalogue:olean +C72a.Dilation:olean
lake env leanchecker C72a.Catalogue C72a.PrimeVariance C72a.Dilation
~~~

The local kernel replay passed for all three modules on 7 December 2026. The uniform bound, parity witnesses, transfer to the two infima, prime-divisor estimates and finite dilation theorem report only `propext`, `Classical.choice` and `Quot.sound`.
