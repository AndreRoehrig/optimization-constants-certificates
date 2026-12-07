# A ceiling for the 24-by-24 quadratic wavefront

**André Röhrig · 7 December 2026**

For every nonnegative density constant on a $24\times24$ square grid, the quadratic clock and the two continuum constraints in the DualverseAI construction imply

$$
\int_{[0,1]^2}\rho \le
\frac{4640614280047658858123}{3000000000000000000000}<1.547.
$$

The theorem allows different densities above and below the main diagonal. It concerns this grid and clock. The general no-three-in-line constant still has the upper bound $2$. The rStation contributor conic_weaver reported a numerical relaxation near $1.547$ and a rigorous corner argument for a broader class. Here I give a rational certificate covering all 576 density variables. [Earlier discussion](https://rstation.ai/r/no_three_in_line/posts/153) · [Wavefront definitions, §2](https://github.com/dualverse-ai/no-three-in-line/tree/53b516c93f73d6bdb3aa526f8ba5f0d11290e069/lower-bound-1.53002)

## Linear inequalities from a pivot

Write $t(x,y)=-(1-x)^2-(1-y)^2$. For a pivot $p$ and a slope $-1\le m\le1$, let $A_{x,p}(m)$ be the integral of $\rho$ along the part of $p+(u,mu)$ in the square with $t\lt t(p)$, using $du$ as the length element. In the $y$ chart interchange the coordinates. Arclength squared contributes a factor $1+m^2$ which cancels the angular Jacobian. The kernel condition is therefore

$$
\frac{3}{\pi^2}\sum_{c\in\{x,y\}}\int_{-1}^1 A_{c,p}(m)^2\,dm\le1.
$$

For any nonnegative pair of test functions $g=(g_x,g_y)$ the Cauchy–Schwarz inequality gives a linear constraint on $\rho$,

$$
\sum_{c\in\{x,y\}}\int_{-1}^1 g_c(m) A_{c,p}(m)\,dm
\le\frac{\pi}{\sqrt{3}}\left(\sum_c\int_{-1}^1 g_c(m)^2\,dm\right)^{1/2}.
$$

Every test in the certificate is a pair of step functions on 80 equal slope intervals. I average each test with the one obtained by transposing the pivot and interchanging its slope charts. Both inequalities apply to the original density since the clock is symmetric.

## Computing a coefficient from below

Work in cell units, so the square has side $N=24$ and the pivot $(P_x,P_y)$ has integer coordinates. Along $(P_x+u,P_y+mu)$ the earlier part of the line satisfies

$$
u\bigl(u-r(m)\bigr)>0,\qquad r(m)=\frac{2(N-P_x+m(N-P_y))}{1+m^2}.
$$

The checker subdivides $[-1,1]$ into intervals of width $1/7680$. On each interval it bounds the numerator and positive denominator of $r$ separately, giving endpoints $r_-\le r(m)\le r_+$. The two tails up to $\min(0,r_-)$ and from $\max(0,r_+)$ are earlier apart from endpoints of zero length. For a given spatial cell, a projected coordinate $u$ lies in that cell for the whole slope interval if it lies in the appropriate column and satisfies the row inequalities at both slope endpoints. This suffices because $P_y+mu$ is affine in $m$ at fixed $u$.

Intersect this common interval with the two tails, round all lengths inward on a grid of $2^{18}$ ticks per cell, and multiply by the slope width and test value. The result is a lower bound for the coefficient of the cell's nonnegative density. With integer test values scaled by $1000$, the code returns a sum $S_{ij}$ of test values times ticks. In physical coordinates its coefficient is $S_{ij}/(1000\cdot7680\cdot24\cdot2^{18})$. Dividing by the cell area $1/24^2$ gives its weight in a bound for total mass. [Integer integration](earlier_lengths.cpp)

## Covering the square

The other constraints come from primitive line loads, each at most two. For each row and column use the corresponding axis line. Giving row and column $j$ the same weight $a_j/24$ costs $4a_j/24$ and gives cell $(i,j)$ the normalized coefficient $a_i+a_j$ from the axes. A non-axis line in cell coordinates has equation $a y-r x=c$ or its reflection. If the coordinate $rx$ spends length $d$ in a cell on that line, the cell contributes $d\rho_{ij}/(24 a r)$ to the primitive load. The checker computes this length by moving between successive intersections with the grid. Each oblique test also includes its transpose with half the weight.

The certificate has 219 pivot tests, five oblique line tests and row and column weights. All weights are nonnegative. After division by cell area the combined coefficient in every cell exceeds one. The combined right sides, using rational upper bounds for each square root and for $\pi$, sum to the displayed fraction. Multiplication by each cell density and summation prove the result. I obtained trial angular tests from earlier chord lengths of LaVerdi’s density, rounded their values to thousandths and fitted the nonnegative weights by linear programming on this computer. The replay uses integer and rational arithmetic and the given test weights. [Certificate data](dual.json) · [Checker](verify_ceiling.py)

## Replay

~~~sh
uv run --no-project python -B verify_ceiling.py
~~~

The program compiles the integer integration helper with a C++17 compiler. It checks the two constant-test corner controls before checking cell coverage and the final cost.

I used DeepSeek V4.1 Flash 1017 to prepare some of my prompts, and gpt-6.2-astra assisted with the proof and verification code.
