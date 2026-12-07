# A lower bound for the Ramsey multiplicity of the seven-clique

**André Röhrig · 7 December 2026**

Every two-colouring of a large complete graph contains monochromatic seven-cliques. I obtain the following lower bounds for their limiting minimum density, denoted by $C_{89d}$.

| Mathematical inputs | Certified lower bound | Factor over the catalogue |
| --- | ---: | ---: |
| Published flag algebra results | $1.8577\times 10^{-10}$ | $3{,}506.02$ |
| Also using Pinho’s six-clique certificate | $1.6877\times 10^{-9}$ | $31{,}851.82$ |

The benchmark is the stronger listed lower bound, $1/\binom{491}{6}=1/18872915147478$. My argument first extends a published inequality to all two-colourings. It then counts the two colours together inside the neighbourhood of a vertex. [Catalogue entry](https://github.com/teorth/optimizationproblems/blob/82efea5/constants/89d.md)

## Extending the flag certificate

In a two-colour graphon let $R_j$ and $B_j$ denote the probabilities that $j$ independent vertices form a red or blue clique. Write $L=1978/10^7$. Interpret an edge in the Parczyk–Pokutta–Spiegel–Szabó certificate for $g_{5,7}$ as blue. On all 12,338 eight-vertex hosts without a blue seven-clique their certificate shows that the independent-five-set density minus its flag expression is at least $L$. The archived rational bound is slightly stronger. Extend each positive semidefinite form by zero on any missing flag rows and columns. Each form still has nonnegative expectation on arbitrary graphons. [Paper, Proposition 4.2, equation (11) and §4.3](https://arxiv.org/abs/2206.04036) · [Original certificate](https://zenodo.org/records/6602512)

There are eight further hosts. Each consists of a blue seven-clique and one vertex of degree zero through seven. The independent-five-set density vanishes on all eight. I averaged the padded flag expression over the placements of the last vertex and its neighbours. On each host, 99 times its blue seven-clique density minus the flag expression exceeds the archived rational bound. Degree zero requires the largest coefficient, between 98.25 and 98.26. Averaging the host inequalities now gives

$$
R_5+99 B_7 \ge L.
$$

In particular $R_5+B_7\ge L/99$. The eight additional inequalities use exact rational arithmetic. The original 12,338 are inputs from the published proof. [Extension checker](verify_ramsey_extension.py)

## Counting both colours at a root

Let $F_{k,l}$ denote the infimum of $R_k+B_l$ over graphons. If $F_{k-1,l}\ge a>0$ and $F_{k,l-1}\ge b>0$, put $m=\max(k,l)$. I claim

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

For the first row start with $F_{2,6}\ge1/15$. Indeed, the union bound on the fifteen edges gives $B_6\ge1-15R_2$, and $R_2\ge1/15$ itself suffices in the other case. The published bounds are $F_{3,5}=24011/3^{12}$, $F_{4,5}\ge0.007688$ and $F_{5,5}\ge0.001524$. The recurrence gives lower bounds successively for $(3,6)$, $(4,6)$, $(5,6)$ and $(6,6)$. For the second row substitute $F_{6,6}\ge8280981029/250000000000000$ directly. This last input is Pinho’s unrefereed certificate, for which a separate replay has been reported. [Published bounds, Theorems 1.2 and 1.4](https://arxiv.org/abs/2206.04036) · [Pinho’s certificate](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3) · [Reported replay](https://github.com/teorth/optimizationproblems/pull/308#issuecomment-6724784525)

In both cases combine the resulting $(6,6)$ bound with $F_{5,7}\ge L/99$ to get $F_{6,7}$. By colour symmetry $F_{7,6}=F_{6,7}$. The diagonal step gives $F_{7,7}\ge F_{6,7}/64$. Sampling with replacement from a finite graph gives a repeated vertex with probability at most $21/n$, so the conclusion transfers to the limiting injective density in the catalogue. [Rational deduction](rooted_bounds.py)

## Replay

Run the following command from this directory.

~~~sh
uv run --no-project python -B verify_ramsey_extension.py
~~~

The bundled gzip preserves the original JSON bytes of the PPSS file `certificates/g_57.json`, distributed under CC BY 4.0. Its uncompressed SHA-256 is `5d7b64c668e4be26bfeb54d7ce4899466435c3e748a5c8384a400a049b62b7ba`. The checker reconstructs the eight host inequalities and checks both rows above. Integer powers bracket every root in the new deduction. [Licence](https://creativecommons.org/licenses/by/4.0/)

I used DeepSeek V4.1 Flash 1017 to prepare some of my prompts, and gpt-6.2-astra assisted with the proof and verification code.
