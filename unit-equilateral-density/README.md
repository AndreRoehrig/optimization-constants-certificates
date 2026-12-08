# An upper bound for the density of planar sets avoiding a unit equilateral triangle

**André Röhrig · 7 December 2026**

Every Lebesgue-measurable subset of the plane that contains no three points forming an equilateral triangle of side one has upper Banach density at most **554087/1000000 = 0.554087**. Czifra, Dúcz, Madarasi, Varga and Zsámboki proved the previous upper bound of $9/16$. I extend their configuration from fourteen points to 18 and impose a Fourier constraint on the pair frequencies of the enlarged configuration. [Previous bound, Theorem 1.2 and Table 2](https://arxiv.org/abs/2611.23097)

Varga had announced the same $9/16$ bound with a fifteen-point probe. The combination of finite congruence constraints and radial Fourier positivity is due to earlier work on independence density. I use that method here with the enlarged point set and the integer weights supplied below. [Varga, Oberwolfach Report 21/2026, Theorem 4](https://ems.press/content/serial-article-files/54359#page=39) · [Ambrus et al., *The density of planar sets avoiding unit distances*](https://arxiv.org/abs/2207.14179)

## Statement and reduction to periodic sets

Write $Q_L=[0,L]^2$ and define the upper Banach density of $E$ by

$$
d^*(E)=\limsup_{L\to\infty}\sup_{u\in\mathbb R^2}
\frac{|E\cap(u+Q_L)|}{L^2}.
$$

Here $|\cdot|$ is Lebesgue area. It suffices to bound the density $d$ of a set periodic with respect to a square lattice. Given $\varepsilon>0$, choose a large square where the density is within $\varepsilon$ of $d^*(E)$. Discard a strip of width one along its boundary and take a compact subset of what remains, losing at most another $\varepsilon$ in density once the square is large. Translate the compact set by the side-length lattice. Points in distinct tiles are separated by at least two, and each tile inherits triangle avoidance from $E$. This proves the reduction by letting $\varepsilon$ tend to zero. [Czifra et al., Lemma 4.2](https://arxiv.org/html/2611.23097v1)

## A finite inequality

Let $P$ have the 18 points given in [the certificate](certificate.json), in the order listed. A quadruple $(a,b,c,e)$ represents $a+b\omega+c\eta+e\omega\eta$, where

$$
\omega=(1+i\sqrt3)/2,\qquad \eta=(5+i\sqrt{11})/6.
$$

The first fourteen quadruples reproduce Table 2 of Czifra et al. in its original order. The additional quadruples are $(2,1,1,3)$, $(1,4,3,-1)$, $(-1,4,4,0)$, $(2,4,2,1)$.

![Unit-distance graph of the probe. The original fourteen vertices are circles, and the added vertices are diamonds.](probe.svg)

Every drawn edge has length one. The labels start at one and follow the coordinate list. A bit mask $M$ records which points of a placement of $P$ lie in $E$. The pair $[s,c_s]$ in the data denotes the term $c_s{\bf 1}_{s\subseteq M}$, with bit zero representing the first point. The integer polynomial

$$
p(M)=\sum_s c_s{\bf 1}_{s\subseteq M}
$$

has maximum $B=55408608$ over all 88,830 admissible masks. To verify the maximum, compute squared distances in $\mathbb Q(\sqrt{33})$, list the 13 triples with all three squared distances equal to one, and exclude masks containing any of them. The remaining subsets are enumerated exhaustively. For a coordinate difference $(a,b,c,e)$, set $A=12a+6b+10c+5e$, $D=6b+5e$ and $G=2c+e$. Expansion in the given basis yields

$$
144|a+b\omega+c\eta+e\omega\eta|^2
=A^2+33e^2+3D^2+11G^2+2(DG-Ae)\sqrt{33}.
$$

Thus a pair is a unit edge exactly when the rational coefficient is $144$ and the coefficient of $\sqrt{33}$ is zero.

Choose a translation uniformly on a period cell and an orthogonal transformation independently with Haar probability. Congruent subsets have equal inclusion probabilities. For a congruence $s'=Us+v$, right multiplication by $U$ preserves Haar measure and the conditional translation by $Rv$ preserves uniform measure on the torus. All coefficients for subsets of size at least three sum to zero within each congruence class. The singleton coefficients sum to $K=107284231$. Write $w_r$ for the total coefficient of pairs at distance $r$, and $f(r)$ for the inclusion probability of such a pair. Taking expectations gives

$$
K d+\sum_r w_r f(r)\le B.
$$

The primary check identifies each shape by distances to ordered anchors. Three noncollinear anchors determine a point uniquely in the plane. On a line, distances to two distinct anchors distinguish its points. The check chooses the least signature over the eligible ordered frames and includes the mutual distances of each frame. The second check instead finds explicit distance-preserving bijections.

## A restriction from planar Fourier analysis

Let $F={\bf 1}_E$ on the period torus. With Fourier coefficients normalized for Haar probability, Parseval gives $\sum_\xi |\widehat F(\xi)|^2=d$ and $|\widehat F(0)|^2=d^2$. The autocorrelation has absolutely summable Fourier coefficients $|\widehat F(\xi)|^2$. Averaging a displacement of length $r$ over its direction therefore gives

$$
f(r)=\sum_\xi |\widehat F(\xi)|^2 J_0(2\pi |\xi|r),\qquad
J_0(x)=\frac{1}{2\pi}\int_0^{2\pi}\cos(x\cos\theta)\,d\theta .
$$

This series may be averaged term by term because its total absolute weight is at most $d$. Define $H(t)=\sum_r w_r J_0(rt)$. There are 20 nonzero pair weights. The exact checks below establish $H(t)\ge a=-7284494$ for all $t\ge0$ and $H(0)=-7284233$. Applying the floor at nonzero frequencies while retaining the actual value at zero yields

$$
B\ge (K+a)d+(H(0)-a)d^2.
$$

For $u=\frac{554087}{1000000}$ the certificate gives $H(0)-a\ge0$, $K+a+(H(0)-a)u>0$ and

$$
u\bigl(K+a+(H(0)-a)u\bigr)-B=\frac{26405356331509}{1000000000000}.
$$

This margin is nonnegative. If $d>u$, the preceding quadratic lower bound would exceed $B$. The periodic reduction proves the stated bound for upper Banach density.

### Pair coefficients

For each row, the radius is determined by $144r^2=A+B\sqrt{33}$. The weight is the sum of the degree-two coefficients at that radius.

| $A$ | $B$ | Pair weight $w_r$ |
| ---: | ---: | ---: |
| 144 | 0 | 26937240 |
| 216 | -24 | -399292 |
| 216 | 24 | -793573 |
| 288 | -48 | 4046889 |
| 288 | 48 | -17191044 |
| 360 | -24 | -4438483 |
| 360 | 24 | -13793526 |
| 432 | 0 | -5997826 |
| 504 | -72 | 2150466 |
| 504 | 72 | -6938224 |
| 576 | -48 | 8524881 |
| 576 | 0 | 8201527 |
| 576 | 48 | 2255771 |
| 648 | -72 | 12711985 |
| 648 | 72 | -9235567 |
| 720 | -96 | -15952106 |
| 720 | 0 | 6290180 |
| 720 | 96 | 846179 |
| 864 | -48 | 1246512 |
| 864 | 48 | -5756222 |

## Certifying every frequency

On a bounded interval the angular integral gives $|J_0'|\le1$ and $|J_0''|\le1/2$. Thus $|H''|\le M=\sum_r |w_r|r^2/2$. On an interval of length $h$ the difference between $H$ and its linear interpolant is at most $Mh^2/8$. The primary verifier bisects until the lower endpoint enclosures, less this interpolation error, certify the whole interval. It accepted 2,003 intervals covering $[0,512]$.

At each integer center $c>0$ the verifier encloses $J_0(c)$ and $J_1(c)$ from their alternating power series with outward integer rounding. Once the terms decrease, the first omitted term bounds the remainder. For a dyadic argument $c+s$ with $|s|\le1/2$, write $J_0(c+s)=\sum A_n s^n$. Its initial coefficients are $A_0=J_0(c)$ and $A_1=-J_1(c)$. Substitution into Bessel's equation gives

$$
c(n+2)(n+1)A_{n+2}=-(n+1)^2 A_{n+1}-cA_n-A_{n-1},\qquad A_{-1}=0.
$$

At $c=0$ the ordinary $J_0$ series gives the coefficients directly. The angular integral bounds every derivative of $J_0$ by one, so the degree-20 Taylor remainder on this half-unit interval is at most $2^{-21}/21!$. Integer square roots enclose the algebraic radii. The bound $|J_0'|\le1$ accounts for the difference between the exact argument and the dyadic argument used for evaluation.

For the unbounded interval, put $v(x)=\sqrt{x}J_0(x)$. Bessel's equation gives $v''+(1+1/(4x^2))v=0$, hence

$$
\frac{d}{dx}\left((1+1/(4x^2))v^2+(v')^2\right)=-\frac{v^2}{2x^3}.
$$

At $x=1$ the alternating series give $3/4\le J_0(1)\le49/64$ and $7/16\le J_1(1)\le1/2$. Since $v'(1)=J_0(1)/2-J_1(1)$, the energy at one is at most $(5/4)(49/64)^2+1/64<1$. Its monotonicity proves $|J_0(x)|\le 1/\sqrt{x}$ for $x\ge1$. The verifier checks that every $rT\ge1$ at $T=512$ and that $\sum_r |w_r|/\sqrt{rT}\le -a$. This covers all $t\ge T$. [NIST, Bessel equation and series](https://dlmf.nist.gov/10.2) · [NIST, integral representations](https://dlmf.nist.gov/10.9)

## The lower end of the interval

Put $h=\sqrt3/2$ and take the horizontal strips $[2jh,(2j+1)h)$ in the vertical coordinate, for all integers $j$. Their density is $1/2$. For a unit equilateral triangle, sort the vertical coordinates of its vertices as $y_1\le y_2\le y_3$. Some side direction is within $30$ degrees of vertical, so $y_3-y_1\ge h$ and the three heights cannot lie in one half-open strip. Each consecutive gap is at most $h$. For example, $y_3-y_2\le y_3-(y_1+y_2)/2\le h$ because the altitude to the midpoint of the opposite side has length $h$. The same argument applies at the bottom vertex. Two different selected strips would require a consecutive gap strictly greater than $h$. This gives the lower bound used for comparison. [Erdős et al., *Euclidean Ramsey theorems. I*](https://www.renyi.hu/~p_erdos/1973-08.pdf)

## Reproduction

The [primary verifier](verify.py) uses only Python's standard library. Run it in this directory with the certificate beside it.

~~~sh
uv run --no-project --no-cache python -B verify.py
~~~

A [second implementation](crosscheck.py) uses direct mask evaluation, distance-matrix isomorphism and directed GNU MPFR evaluations of $J_0$ and $J_1$. It certifies bounded intervals using the value and derivative at the midpoint. With NumPy and gmpy2 installed, run the following command. [GNU MPFR manual](https://www.mpfr.org/mpfr-current/mpfr.html)

~~~sh
uv run --no-project --no-cache python -B crosscheck.py
~~~

I found the weights by optimizing a finite linear program with congruence constraints and sampled radial Fourier constraints, then converted the weights to integers. Both verification paths start from those integers and prove the stated inequality on the entire frequency axis. The two implementations are part of this submission. Independent third-party review is pending.

## Assistance

I used DeepSeek V4.1 Flash 1017 in earlier project work and gpt-6.2-astra for assistance with this search, proof and verification code.
