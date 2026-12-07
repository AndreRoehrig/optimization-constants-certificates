# A lower bound for the Ramsey multiplicity of the seven-clique

**André Röhrig · 7 December 2026**

Every two-colouring of a large complete graph contains monochromatic seven-cliques. For their limiting minimum density I obtain

$$
C_{89d} \ge 1.69556\times10^{-9}=\frac{42389}{25000000000000}.
$$

This is 32,000.16 times the strongest lower bound previously listed, $1/\binom{491}{6}=1/18872915147478$. I extend a flag inequality to unrestricted two-colourings, combine it with Ricardo Pinho’s six-clique certificate, and count both colours in the neighbourhood of the same vertex. [Catalogue at the comparison date](https://github.com/teorth/optimizationproblems/blob/82efea5e49b05f002365c6fb2d52dd1a57e804ad/constants/89d.md)

## Extending the flag certificate

In a two-colour graphon let $R_j$ and $B_j$ denote the probabilities that $j$ independent vertices form a red or blue clique. I obtain

$$
R_5+\gamma B_7\ge L,\qquad \gamma=982563/10000,\qquad L=19779979/10^{11}.
$$

I used the flag vectors from the Parczyk–Pokutta–Spiegel–Szabó certificate for $g_{5,7}$ as a starting point. A flag is an induced graph with an ordered set of distinguished vertices, called its roots. I interpret a graph edge as blue, multiply each vector entry by $10^7$ and round to the nearest integer, with ties to even. Flags absent from the archive receive the zero vector. The resulting integer Gram matrices specify a new certificate on unrestricted graphs. [Paper, Proposition 4.2, equation (11) and §4.3](https://arxiv.org/abs/2206.04036) · [Original data](https://zenodo.org/records/6602512)

For each root size $k=0,2,4,6$, take an ordered root tuple and partition the other $8-k$ vertices into two equal tails. For the ordered type of these roots, take the dot product of the two flag vectors divided by $10^{14}$, assigning zero to an unlisted rooted type or flag. Equivalently, average over all $8!$ orderings and use the first and second half of the tail. The checker counts unordered tail pairs once and multiplies by $2(((8-k)/2)!)^2$. This gives every ordering its correct weight. Sum these four averages to obtain $S(H)$ on an eight-vertex host $H$.

The graphon expectation of $S$ is nonnegative. Conditional on the sampled root vertices and their shared edge colours, the flags on the two tails are independent and identically distributed. Their expected dot product is the squared norm of the conditional mean vector. This applies separately to each listed rooted type, including its probability of occurrence.

The checker proves on every host that the independent-five-set density plus $\gamma$ times the blue seven-clique density exceeds $L+S(H)$. The smallest excess is $95814720/4032000000000000000$. To verify completeness, it enumerates all vertex orderings of nondecreasing degree, selects the least adjacency mask and counts how many orderings attain it. This count is the automorphism-group order. The 12,346 canonical masks are distinct, and their orbit sizes sum to $2^{28}=268435456$, the total number of labelled eight-vertex graphs. Taking graphon expectations proves the inequality, hence $F_{5,7}\ge L/\gamma$. [Integer-square construction](verify_all_hosts.py) · [Exhaustive host checker](all_hosts.cpp)

## Counting both colours at a root

Let $F_{k,l}$ denote the infimum of $R_k+B_l$ over graphons. If $F_{k-1,l}\ge a\gt 0$ and $F_{k,l-1}\ge b\gt 0$, put $m=\max(k,l)$. I claim

$$
F_{k,l}\ge \min_{0\le t\le1}\bigl(a t^m+b(1-t)^m\bigr)
=\left(a^{-1/(m-1)}+b^{-1/(m-1)}\right)^{-(m-1)}.
$$

To see this, let $W(x,y)$ be the red edge weight and $p(x)=\int W(x,y)\,dy$. At root $x$, apply the first hypothesis with vertex measure $W(x,y)\,dy/p(x)$ and multiply by $p(x)^m$. Apply the second hypothesis with blue-neighbour measure $(1-W(x,y))\,dy/(1-p(x))$ and multiply by $(1-p(x))^m$. A term of zero total weight contributes zero. Add the two inequalities and integrate over $x$.

Consider their red terms. In the first, $x$ is one of the $k$ vertices of the red clique. Its extra factor is $p(x)^{m-k+1}\le p(x)$. By symmetry the integrated term is bounded by the red-clique integral weighted by $k^{-1}\sum_i p(v_i)$. In the second, the $k$ vertices form a red clique and $x$ lies outside it. Drop the factor $(1-p(x))^{m-k}\le1$. The remaining factor integrated over $x$ is at most

$$
\int \prod_{i=1}^k (1-W(x,v_i))\,dx
\le \frac1k\sum_{i=1}^k\int (1-W(x,v_i))\,dx
=1-\frac1k\sum_{i=1}^k p(v_i).
$$

The two red terms therefore sum to at most $R_k$. The same argument with the colours interchanged bounds the two blue terms by $B_l$. The sum of the right sides is at least the stated minimum. Differentiation gives its closed form, with $a t^{m-1}=b(1-t)^{m-1}$ at the minimizer. At equal inputs the result is $2^{1-m}a$. One-vertex neighbourhood arguments for this problem go back at least to Conlon. [Conlon, Theorem 3](https://arxiv.org/abs/0711.4999)

## Substitution for the seven-clique

Ricardo Pinho’s round-three six-clique certificate gives $F_{6,6}\ge8280981029/250000000000000$. Its 340 integer Gram blocks consist of 170 types in each colour. A. Canli independently checked the finite coefficient inequalities. I also replayed the archived C++ checker and wrote a Lean checker that reconstructs the Gram matrices and processes all 12,346 eight-vertex graph classes. [Pinho’s certificate](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3) · [Canli’s replay](https://github.com/teorth/optimizationproblems/pull/308#issuecomment-6724784525)

Combining this input with $F_{5,7}\ge19779979/9825630000000$ gives $F_{6,7}\ge108516174651/10^{18}$. Colour symmetry gives $F_{7,6}=F_{6,7}$. The diagonal step divides by 64, and rounding down gives the stated bound. Sampling seven vertices with replacement from a graph on $n$ vertices has a collision with probability at most $21/n$, which tends to zero. [Exact rational deduction](rooted_bounds.py) · [Lean neighbourhood proof](lean/C89d/Descent.lean)

## Lean proof

The theorem `C89d.six_clique_certificate` proves Pinho’s rational inequality from his integer factors. It quantifies over every finite vertex set, symmetric Boolean edge colouring and nonnegative system of vertex weights. The inequality is homogeneous, so the weights may have any total mass. The theorem `C89d.catalogue_record` gives the seven-clique bound for the lower limit of the minimum density over all simple graphs. Lean identifies monochromatic seven-sets with their $7!$ ordered injective tuples and proves that the resulting denominator is exactly $\binom{n}{7}$. The finite theorem also gives the explicit sampling error $2(1-(n)_7/n^7)$, where $(n)_7=n(n-1)\cdots(n-6)$. [Theorem statements](lean/C89d/Conclusion.lean) · [Seven-set normalization](lean/C89d/SevenSets.lean) · [Minimum over graphs](lean/C89d/Minimum.lean)

Lean checks these steps.

1. A verified induction over one-vertex extensions covers every symmetric loopless adjacency matrix on eight vertices by the 12,346 supplied representatives. [Exhaustive graph cover](lean/C89d/Cover.lean)
2. For each of the four root sizes, an ordered graph specifies two flags with shared roots and disjoint tail positions. Lean verifies the edge-bit projections, the stored dot products of the integer rows and the whole sum over all 40,320 label orders. The six-clique calculation uses both colours. [Flag coordinates](lean/C89d/Projection.lean) · [Gram matrices](lean/C89d/Gram.lean) · [Order enumeration](lean/C89d/Walk.lean) · [Six-clique coefficients](lean/C89d/OrderedProof.lean)
3. Under independent vertex sampling with replacement, the expectation of every Gram coordinate product is a square conditional on the root. Lean connects those coordinates to the exhaustive host inequalities, then converts their clique indicators to the corresponding homogeneous weighted counts. [Square averaging](lean/C89d/Averaging.lean) · [Certificate soundness](lean/C89d/Soundness.lean)
4. The rooted inequalities, a rational tangent bound for the seventh power, and the injective sampling estimate give the final rational. [Neighbourhood argument](lean/C89d/Descent.lean) · [Rational substitutions](lean/C89d/Record.lean) · [Injective densities](lean/C89d/Catalogue.lean)

## Replay

From this directory run

~~~sh
./lean/check.sh
~~~

The script needs uv, Python 3.10 or later, a C++17 compiler, and Lake for the Lean release in `lean/lean-toolchain`. It obtains Pinho’s archived factors at the pinned commit, verifies their SHA-256, and checks all four generated input digests before invoking Lake. To use a local copy, pass the path to `c6_ordered_type8.cert.xz` as the sole argument. The first build also obtains the pinned mathlib dependencies and compiled cache. Subsequent builds reuse Lake’s local cache. The exhaustive checks use `native_decide`. The axiom audit reports `Lean.ofReduceBool` and `Lean.trustCompiler` alongside the usual mathematical axioms. The rejection controls detect duplicate hosts and an increase of $10^{-11}$ in the six-clique target. [Replay script](lean/check.sh) · [Axiom audit](lean/Audit.lean) · [Controls](lean/Controls.lean)

For a separate integer replay of the unrestricted five-/seven-clique certificate and final arithmetic, run

~~~sh
uv run --no-project python -B verify_all_hosts.py
~~~

The bundled gzip preserves the original JSON bytes of the PPSS file `certificates/g_57.json`, distributed under CC BY 4.0. Its uncompressed SHA-256 is `5d7b64c668e4be26bfeb54d7ce4899466435c3e748a5c8384a400a049b62b7ba`. This replay uses a C++17 compiler with a 128-bit integer type. [Original data](https://zenodo.org/records/6602512) · [Licence](https://creativecommons.org/licenses/by/4.0/)

I used DeepSeek V4.1 Flash 1017, and gpt-6.2-astra assisted with the proof and Lean code.
