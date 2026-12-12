# A 25-point upper bound for planar sets avoiding a unit equilateral triangle

**André Röhrig · 12 December 2026**

Let $D$ be the supremum of the upper Banach densities of Lebesgue-measurable subsets of the plane with no three points at pairwise distance one. I obtain

$$
D < \frac{549921200356064}{10^{15}} = 0.549921200356064.
$$

The [Lean theorems](C100a/Result.lean) give both the exact algebraic upper bound and this strict rational inequality. The lower bound of $1/2$ remains unchanged.

## The 25-site probe

The [21-point configuration of Ricardo Pinho](https://github.com/rpinho/c100-triangle-certificate/tree/9fc6c4c26915cf9631688fccb841da9d5d659730) and the [24-point configuration of Milo](https://github.com/milo417/optimizationproblems-certificates/tree/6d5035d1adf8526d5f754285a537f0fb05e45446/c100a) share 20 sites. I combined their scores on a single binary assignment to the 25 sites in their union. I then optimized all 25 single-site and 300 pair coefficients together with 225 new transfers.

![Unit-distance graph of the 25 sites. Circles are shared, squares 18 through 21 belong only to Milo’s configuration, and diamond 24 belongs only to Pinho’s.](probe.svg)

Every edge has length one. The labels follow the [certificate](C100a/certificate.txt) from 0 to 24. Adding site 24 to Milo’s configuration creates the three triangles outlined in orange, with vertex sets $(3,6,24)$, $(6,12,24)$ and $(10,23,24)$. An avoiding set can contain at most two vertices of each triangle.

A transfer adds a function of the occupancy pattern on one list of sites and subtracts the same function on a congruent list. Under a uniform translation modulo the period, a uniform rotation and a fair choice of reflection, these functions have equal expectations. A transfer can reduce the maximum score over assignments while leaving the mean unchanged.

The [integer witness](C100a/certificate.txt) contains the expanded and regrouped transfers. Each matching is checked by comparing the exact squared distances of corresponding pairs. The finite checker also checks all triangle penalties and both branches of each binary split. The remaining 18 probes consist of eight auxiliary configurations from Milo, two grids, seven integer inequalities and a path inequality.

## From the certificate to the density bound

For a periodic avoiding set of density $d$, write $F(r)$ for the probability that both ends of a randomly placed segment of length $r$ belong to the set. The [finite argument](C100a/Finite.lean) yields

$$
Kd+\sum_r w_r F(r)\le B,\qquad K=3259431439498837553,\quad B=1774026108646060329.
$$

There are 108 radii. By [Parseval](C100a/Torus.lean) and [angular averaging](C100a/Rotation.lean), the spectral weights are nonnegative, have sum $d$, and have mass $d^2$ at frequency zero. For the angular mean $J_0(x)$ of $\cos(x\cos\theta)$, the required [frequency estimate](C100a/Axis.lean) is

$$
H(t)=\sum_r w_rJ_0(rt)\ge A=-105841348103372384\quad(t\ge0).
$$

At zero, $G=H(0)=25766807536488664$. The [angular integral](C100a/Angle.lean) satisfies the Bessel equation. Lean checks 36,865 polynomial pieces using exact integer arithmetic. It bounds the residual in the differential equation, propagates the error between pieces and accounts for rounding in both the arguments and the evaluations. A curvature bound certifies every interval through frequency 12,288. The [decay estimate](C100a/Decay.lean) $xJ_0(x)^2\le1$ for $x\ge1$ controls the [remaining tail](C100a/Radii.lean).

Consequently $(G-A)d^2+(K+A)d\le B$. The [positive root](C100a/Spectrum.lean) lies strictly between $0.549921200356063$ and $0.549921200356064$. The lower endpoint concerns only the root of the quadratic. The lower bound on the optimum remains unchanged.

Finally, repeat the portion of an arbitrary measurable avoiding set in a square of side $R$ with period $R+2$ in each direction. The [gap argument](C100a/Separation.lean) ensures no unit edge crosses between copies. The area correction tends to one uniformly in the square’s position, giving the [upper Banach density bound](C100a/Banach.lean).

## A coloring of the plane at density 1/2

The upper bound limits how much of the plane an avoiding set can occupy. The [classical stripe construction](https://github.com/AndreRoehrig/optimization-constants-certificates/blob/73a83f74e7b908fce1d4e9a319edb1a24a1089ae/unit-equilateral-density/README.md#the-lower-end-of-the-interval) attains the lower bound of $1/2$. Whether a denser set exists remains open.

![Alternating teal and cream strips of height √3/2. Three unit equilateral triangles on the left each meet both colors. On the right, the same probe has 13 sites in teal and 12 in cream.](stripes.svg)

Set $h=\sqrt{3}/2$, the altitude of a unit equilateral triangle. Paint the points with $2kh\le y<(2k+1)h$ teal for every integer $k$, and paint the rest cream. Each boundary belongs to the strip above it. In the placement on the right, 13 sites land in teal and 12 in cream. Averaging over a full vertical period gives each site a probability of exactly $1/2$ of landing in teal.

**Why both colors always occur.** Some side of a unit equilateral triangle is within $30^\circ$ of vertical, so its vertical span is at least $h$. The three vertices cannot fit inside one half-open strip. If all three had the same color, at least one gap between consecutive heights would have to exceed $h$. Neither gap can be that large. The highest vertex is exactly $h$ from the midpoint of the opposite side, which lies at or below the middle height. The same argument applies at the lowest vertex.

## Reproduce the proof

From this directory with elan, Git, Bash and GNU coreutils installed, run

```sh
export LEAN_NUM_THREADS=2
lake exe cache get $(awk '/^public import Mathlib[.]/{print $3}' C100a/*.lean | sort -u)
bash verify.sh
lake env lean tests/Reject.lean
```

The project pins Lean and mathlib 4.36.0. The verification script checks the file hashes, builds the project, audits the axioms and replays the proof modules with Lean’s kernel. The [15 small tests](tests/Reject.lean) include mismatched distances, false triangles and incorrect polynomial data.

The general theorem `C100a.triangle_density_le_of_check` takes two Boolean equalities as hypotheses. It uses only `propext`, `Classical.choice` and `Quot.sound`. The [finite](C100a/Checked.lean) and [frequency](C100a/CheckedAxis.lean) checks discharge those hypotheses using `native_decide`. The final theorem `C100a.triangle_density_strict` therefore also relies on Lean’s native compiler and runtime for those two computations. See the [audit](tests/Audit.lean) and [recorded output](axioms.log).

## Attribution

This builds on the geometric Fourier method of [Ambrus et al.](https://arxiv.org/abs/2207.14179), the triangle bounds of [Czifra et al.](https://arxiv.org/abs/2611.23097), [my earlier 18-site construction](https://github.com/teorth/optimizationproblems/pull/628) and the subsequent work of [Lluis Eriksson](https://github.com/lluiseriksson/equilateral-triangle-density-c100/tree/19384005f81dc6a36a0f7da86d6a802f23c615f5), Ricardo Pinho and Milo. The [Eriksson](ERIKSSON-LICENSE.txt) and [Pinho](PINHO-LICENSE.txt) notices are included.

The result is unrefereed and awaits independent verification.

## AI disclosure

I used DeepSeek V4.1 Flash 1017 in earlier project work and gpt-6.3-astra for assistance with this search, proof and verification code.
