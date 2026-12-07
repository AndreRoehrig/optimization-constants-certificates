# A density above 1.54 for the no-three-in-line problem

**André Röhrig · 7 December 2026**

I obtain $C_{98a}\ge 29568259/19200000=1.540013489583\ldots$ using a new rational density and the quadratic-wavefront lifting theorem. The previous catalogue entry is $22100911/14400000=1.534785486111\ldots$. I also give a covering inequality showing that every density on this grid with this clock has mass below $1.547$. [Catalogue](https://github.com/teorth/optimizationproblems/blob/82efea5/constants/98a.md) · [Proof of the construction ceiling](ceiling.md)

## The lower bound

Let $F(n)$ be the maximum number of points in the integer $n\times n$ grid with no three collinear. DualverseAI’s Theorem 3.1 applies to a nonnegative step density with a uniform primitive-line margin and a uniform earlier-pair kernel margin. For such a density of total mass $M$, it gives $F(n)\ge(M-\varepsilon)n$ for every $\varepsilon\gt0$ and every sufficiently large $n$. The analytic lifting theorem is an unrefereed input. My contribution is the new density, the verification of its two margins and the separate ceiling. [Lifting theorem and kernel definitions](https://github.com/dualverse-ai/no-three-in-line/tree/53b516c93f73d6bdb3aa526f8ba5f0d11290e069/lower-bound-1.53002)

Use the clock $t(x,y)=-(1-x)^2-(1-y)^2$ on the unit square. Divide the square into $24\times24$ cells and assign each cell the corresponding table entry divided by 100,000. Use half-open cells, including the right endpoint in the last cell. I started from LaVerdi’s December density, recomputed the earlier chord integrals and adjusted the 300 independent entries of the symmetric table. The search constrained oblique line loads and added pivots near local kernel maxima between grid lines. The supplied table fixes the construction independently of the search software. [Density table](density.json) · [LaVerdi’s starting construction](https://github.com/alexanderlvdi/baku-verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/16-no-three-in-line-2d-c98)

The sum of the table entries is 88,704,777. Division by $576\cdot100000$ gives the claimed mass. The largest primitive line load is $19967/10000=1.9967$, leaving a margin of $33/10000$. For a non-axis direction of primitive height $a$ and secondary component $r$, write a line in cell units as $ay-rx=c$ and include both reflections. The line load is piecewise affine in $c$ between grid-corner intercepts, so sweeping those intercepts suffices. Axis loads are row or column sums. For $a\ge4$ the maximum density divided by $a$ bounds the load by projection onto the dominant coordinate. [Line sweep](verify_lower.py)

For the kernel I used the exact interval arithmetic from the pinned DualverseAI supplement. I set the accepted upper enclosure to $999999900/10^9$ and allowed up to 250,000 boxes per starting tile. Each terminal box proves a uniform upper bound for all its pivots. The verifier covers the closed half-square including the diagonal, and transpose symmetry supplies the other half. The exact run checked 2,254,603 boxes, with 1,690,590 terminal boxes and maximum depth 16. The largest accepted upper enclosure was $999999894/10^9$, giving a kernel margin of at least $106/10^9$. This completes the two strict inequalities in the lifting theorem. [Kernel code and interval derivation](https://github.com/dualverse-ai/no-three-in-line/tree/53b516c93f73d6bdb3aa526f8ba5f0d11290e069/lower-bound-1.53002/supplement) · [Replay and source hashes](verify_lower.py)

## What this grid can achieve

For this same clock, the mass of every feasible $24\times24$ density is at most $4640614280047658858123/3000000000000000000000$. This leaves less than $0.00686$ above the construction. The proof permits asymmetric densities. The upper bound for the unrestricted no-three-in-line constant remains $2$. [Covering proof and integer certificate](ceiling.md)

## Replay

Run these commands from this directory.

~~~sh
uv run --no-project python -B verify_lower.py
uv run --no-project python -B verify_ceiling.py
~~~

The lower-bound replay uses a C11 compiler with OpenMP and fetches two hash-pinned source files. For an offline replay, pass the pinned checkout’s supplement directory as the argument to `--supplement`. The ceiling replay uses a C++17 compiler and the included certificate. Both use the Python standard library.

I used DeepSeek V4.1 Flash 1017 to prepare some of my prompts, and gpt-6.2-astra assisted with the proof and verification code.
