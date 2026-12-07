# Lower bounds for the Ramsey multiplicity of the seven-clique

**André Röhrig · 7 December 2026**

I extend the published Parczyk–Pokutta–Spiegel–Szabó flag certificate to graphs with blue seven-cliques. The extension and two short counting arguments give the following lower bounds on the density of monochromatic seven-cliques.

| Hypotheses | Exact lower bound | Factor over the previous catalogue lower bound |
| --- | --- | ---: |
| Published mathematical inputs | 989 / 8192000000000 | 2,278.48 |
| Also using Pinho’s November six-clique certificate | 320099535580902610483249 / 704000000000000000000000000000000 | 8,581.27 |

Both comparisons use the stronger of the previous catalogue entries, 1 / 18872915147478. The same new eight-host calculation is used in both rows. [Previous catalogue bounds](https://github.com/teorth/optimizationproblems/blob/04e4ee6a1893dcc363a922bdc8156509935b7d9e/constants/89d.md)

## Extending the off-diagonal certificate

Write Rⱼ and Bⱼ for the probabilities that independent sampled vertices form a red or blue j-clique in a graphon. Put L = 1978 / 10000000. Give an edge of the graph in the published certificate the colour blue. On all 12,338 isomorphism classes of blue-seven-clique-free eight-vertex hosts, the certificate bounds the independent-five-set density minus its flag expression from below by at least L. The original rational bound is slightly larger. I retain all its positive semidefinite forms, extending them by zero on missing flag rows and columns. Positivity of their averages now applies to every graphon. [Parczyk, Pokutta, Spiegel and Szabó, Proposition 4.2, equation (11) and §4.3](https://arxiv.org/abs/2206.04036) · [Original data](https://zenodo.org/records/6602512)

Exactly eight further host types need an inequality. A host containing a blue seven-clique consists of that clique and an eighth vertex of degree 0 through 7. Its independent-five-set density vanishes. The checker averages each padded flag product over the labelled placements of the apex and its neighbours. It tests, in each case, that 99 times the blue seven-clique density minus the flag expression is at least the original archived rational bound. The largest required coefficient is between 98.25 and 98.26 and occurs at degree zero. Together the host inequalities give

~~~math
R_5+99 B_7\ \geq\ L
~~~

in every graphon, also with colours interchanged. The weighting for each rooted type is the one in the archived certificate. The checker compares exact integers and fractions before printing decimal summaries.

## A bound using published inputs

Sample a pair of vertices, sample its edge colour, and call that colour red temporarily. Let d be the mass of its common red neighbourhood. In a fractional graphon the neighbourhood measure has density equal to the product of the two red edge weights. For d positive, apply the displayed inequality on that neighbourhood with its measure divided by d, and multiply by the seventh power of d. For d zero the resulting inequality also holds.

The five-clique term is the unnormalized probability of five red vertices completing the sampled edge to a red seven-clique, times the square of d. After averaging it is at most the total monochromatic seven-clique density C. The seven-clique term for the opposite colour is bounded by its unweighted global density, since all weights are at most one. Its average is at most C. Goodman’s identity gives an average common-neighbour mass of at least one quarter. Indeed the monochromatic triangle density is one minus three times the average of p(1−p), where p is a vertex’s red degree. Jensen's inequality gives

~~~math
100C\ \geq\ L\,\mathbf E[d^7]\ \geq\ L/4^7.
~~~

This is the first row in the table.

## A stronger bound using the six-clique certificate

A pair (a,b) at (k,l) means every graphon has red k-clique density at least a or blue l-clique density at least b. Suppose (a,b) works at (k−1,l) and (u,v) at (k,l−1). Choose p and s strictly between zero and one. If at least mass s of the vertices have red degree at least p, apply the first pair in each of their red neighbourhoods. A blue alternative gives a global blue density of at least the local one times the l-th power of p. If the global blue density is below that threshold, integrating the red alternative gives the red conclusion. In the other case at least mass 1−s has blue degree at least 1−p. Reversing colours there gives the pair

~~~math
\left(\min\{s p^{k-1}a,(1-p)^k u\},\,
      \min\{p^l b,(1-s)(1-p)^{l-1}v\}\right).
~~~

This is a two-parameter version of Conlon’s neighbourhood argument. Use the extended certificate to start at (5,7) with a = 8026 / 1000000000 and b = (L−a)/99. At (6,6) use Pinho’s lower bound D = 8280981029 / 250000000000000 for the sum of the two densities, split as D(1−s)/(2−s) and D/(2−s). Take p = 607/1000 and s = 88/1000 at (6,7). The colour reversal gives (7,6). At (7,7) take both parameters equal to one half. The two resulting coordinates agree with the second row of the table. The probability of a repeated vertex in seven draws from a finite n-vertex graph tends to zero, so these graphon bounds apply to the catalogue’s injective density. [Conlon, Theorem 3](https://arxiv.org/abs/0711.4999) · [Pinho’s six-clique certificate](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3) · [Reported replay](https://github.com/teorth/optimizationproblems/pull/308#issuecomment-6724784525)

## Replay

From this directory, run

~~~sh
uv run --no-project python -B verify_ramsey_extension.py
~~~

The included gzip contains the original JSON bytes of the PPSS file *certificates/g_57.json*, distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Its uncompressed SHA-256 is 5d7b64c668e4be26bfeb54d7ce4899466435c3e748a5c8384a400a049b62b7ba. The calculation checks the eight new hosts and both rational deductions. It uses the published inequalities on the original admissible hosts and uses the six-clique result only for the second deduction.

I used DeepSeek V4.1 Flash 1017 for some prompts, with additional assistance from Codex.
