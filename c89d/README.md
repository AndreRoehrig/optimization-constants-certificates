# A lower bound for the Ramsey multiplicity of the seven-clique

**André Röhrig · 7 December 2026**

Every two-colouring of a large complete graph contains monochromatic seven-cliques. I obtain the following lower bounds for their limiting minimum density, denoted by $C_{89d}$.

| Mathematical inputs | Certified lower bound | Factor over the catalogue |
| --- | ---: | ---: |
| Published flag algebra results | $1.86372\times 10^{-10}$ | $3{,}517.38$ |
| Also using Pinho’s six-clique certificate | $1.69556\times 10^{-9}$ | $32{,}000.16$ |

The benchmark is the stronger listed lower bound, $1/\binom{491}{6}=1/18872915147478$. My argument first extends a published inequality to all two-colourings. It then counts the two colours together inside the neighbourhood of a vertex. [Catalogue entry](https://github.com/teorth/optimizationproblems/blob/82efea5/constants/89d.md)

## Extending the flag certificate

In a two-colour graphon let $R_j$ and $B_j$ denote the probabilities that $j$ independent vertices form a red or blue clique. I obtain

$$
R_5+\gamma B_7\ge L,\qquad \gamma=982563/10000,\qquad L=19779979/10^{11}.
$$

I used the flag vectors from the Parczyk–Pokutta–Spiegel–Szabó certificate for $g_{5,7}$ as a starting point. A flag is an induced graph with an ordered set of distinguished vertices, called its roots. I interpret a graph edge as blue, multiply each vector entry by $10^7$ and round to the nearest integer, with ties to even. Flags absent from the archive receive the zero vector. The resulting integer Gram matrices specify a new certificate on unrestricted graphs. [Paper, Proposition 4.2, equation (11) and §4.3](https://arxiv.org/abs/2206.04036) · [Original data](https://zenodo.org/records/6602512)

For each root size $k=0,2,4,6$, take an ordered root tuple and partition the other $8-k$ vertices into two equal tails. For the ordered type of these roots, take the dot product of the two flag vectors divided by $10^{14}$, assigning zero to an unlisted rooted type or flag. Equivalently, average over all $8!$ orderings and use the first and second half of the tail. The checker counts unordered tail pairs once and multiplies by $2(((8-k)/2)!)^2$. This gives every ordering its correct weight. Sum these four averages to obtain $S(H)$ on an eight-vertex host $H$.

The graphon expectation of $S$ is nonnegative. Conditional on the sampled root vertices and their shared edge colours, the flags on the two tails are independent and identically distributed. Their expected dot product is the squared norm of the conditional mean vector. This applies separately to each listed rooted type, including its probability of occurrence.

The checker proves on every host that the independent-five-set density plus $\gamma$ times the blue seven-clique density exceeds $L+S(H)$. The smallest excess is $95814720/4032000000000000000$. To verify completeness, it enumerates all vertex orderings of nondecreasing degree, selects the least adjacency mask and counts how many orderings attain it. This count is the automorphism-group order. The 12,346 canonical masks are distinct, and their orbit sizes sum to $2^{28}=268435456$, the total number of labelled eight-vertex graphs. Taking graphon expectations proves the inequality, hence $F_{5,7}\ge L/\gamma$. [Integer-square construction](verify_all_hosts.py) · [Exhaustive host checker](all_hosts.cpp)

An earlier check retains the original rational matrices and evaluates the eight additional hosts containing a blue seven-clique. It gives the weaker inequality $R_5+99B_7\ge1978/10^7$ using the 12,338 original host inequalities as published inputs. [Eight-host argument and checker](verify_ramsey_extension.py)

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

For the first row start with $F_{2,6}\ge1/15$. Indeed, the union bound on the fifteen edges gives $B_6\ge1-15R_2$, and $R_2\ge1/15$ itself suffices in the other case. The published bounds are $F_{3,5}=24011/3^{12}$, $F_{4,5}\ge0.007688$ and $F_{5,5}\ge0.001524$. The recurrence gives lower bounds successively for $(3,6)$, $(4,6)$, $(5,6)$ and $(6,6)$. For the second row substitute $F_{6,6}\ge8280981029/250000000000000$ directly. I replayed Pinho’s unrefereed six-clique certificate using his archived checker. It verified 340 integer-square blocks on all 12,346 classes, exhaustive labelled coverage and random-colouring normalization. A separate replay by A. Canli is also available. [Published bounds, Theorems 1.2 and 1.4](https://arxiv.org/abs/2206.04036) · [Pinho’s certificate](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3) · [Reported replay](https://github.com/teorth/optimizationproblems/pull/308#issuecomment-6724784525)

In both cases combine the resulting $(6,6)$ bound with $F_{5,7}\ge L/\gamma$ to get $F_{6,7}$. By colour symmetry $F_{7,6}=F_{6,7}$. The diagonal step gives $F_{7,7}\ge F_{6,7}/64$. Sampling with replacement from a finite graph gives a repeated vertex with probability at most $21/n$, so the conclusion transfers to the limiting injective density in the catalogue. [Rational deduction](rooted_bounds.py)

## Replay

Run the following command from this directory.

~~~sh
uv run --no-project python -B verify_all_hosts.py
~~~

The bundled gzip preserves the original JSON bytes of the PPSS file `certificates/g_57.json`, distributed under CC BY 4.0. Its uncompressed SHA-256 is `5d7b64c668e4be26bfeb54d7ce4899466435c3e748a5c8384a400a049b62b7ba`. The program needs Python 3.10 or later and a C++17 compiler with a 128-bit integer type. It reconstructs the integer squares, proves every host inequality and checks both rows above. Integer powers bracket every root in the new deduction. [Licence](https://creativecommons.org/licenses/by/4.0/)

I used DeepSeek V4.1 Flash 1017 to prepare some of my prompts, and gpt-6.2-astra assisted with the proof and verification code.
