# The exponent for commutators close to the identity is one

[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026 · [C85a](https://teorth.github.io/optimizationproblems/constants/85a.html)

[Lean formalization](lean/C85/Catalogue.lean) · [Reproduction instructions](lean/README.md) · [Overview](README.md)

The [Zenodo preprint](https://doi.org/10.5281/zenodo.25203280) develops this proof for Popa’s prescribed error and proves that both infima agree. [PDF](Popa-commutators.pdf) · [Citation](README.md#paper-and-citation)

## Statement

For an infinite-dimensional complex Hilbert space $H$, put
```math
m_H(\varepsilon)=\inf\{\|D\|\|X\|:D,X\in B(H),\ \|DX-XD-I\|\le\varepsilon\}.
```

**Theorem.** For every integer $K\ge 1$, for all sufficiently small $\varepsilon\gt 0$,
```math
\frac12\log(1/\varepsilon)\ \le\ m_H(\varepsilon)\ \le\ C_K(\log(1/\varepsilon))^{1+2/K}.
```
Here $C_K$ is finite and independent of $H$. In particular
```math
\boxed{\displaystyle C_{85}=\limsup_{\varepsilon\downarrow0}
\frac{\log m_H(\varepsilon)}{\log\log(1/\varepsilon)}=1.}
```

The argument needs no uniform bound on $C_K$ as $K$ grows. The stronger endpoint estimate $m_H(\varepsilon)=O(\log(1/\varepsilon))$ does not follow.

## Idea

Tao's block construction turns the problem into making all but one entry in the final column of a commutator vanish. We encode these equations by a change of basis between two matrix differential operators. Both operators split into finite blocks, with different partitions of the same countable set. On each block we can diagonalize order by order. The remaining scalar equations involve an exponent multiplied by $n$, the number of rows in Tao's construction.

A return edge that closes a directed cycle of length $k$ first affects the diagonal at order $k$. We share a correction among many such edges in one block. Each other vertex in that block receives at most half the size of the correction. This gives a contraction even when both partitions are considered simultaneously. After matching the diagonal coefficients through degree $K+1$, the remaining scalar exponential is bounded on the scale $n^{-1/K}$. That is enough to obtain every exponent above one.

## 1. From a change of basis to a commutator

Fix $n\ge 2$ and write $t=1/n$. Work with formal power series in a central variable $z$ modulo $z^{n+1}$. The map $`\mathcal D=t z^3\,d/dz`$ is a derivation on this quotient since it raises degree by two. We can also compute the series to all orders, since each coefficient depends on finitely many previous coefficients. Only the first $n$ positive degrees enter the commutator. Write $[A,B]=AB-BA$.

Suppose $u,v,w$ are operators of norm $O_K(1)$ on a Hilbert space $E$, and $F(0)=I$ satisfies
```math
(u+zv+z^2 I)F-\mathcal D F=F(u+zw). \tag{1}
```
Write $F=I-\sum_{j=0}^{n-1}c_j z^{j+1}$ and $c_{-1}=0$. At order one we have $w=v-[u,c_0]$. At order $j+2$ for $0\le j\le n-2$ we obtain
```math
[u,c_{j+1}]+[v,c_j]+(1-j/n)c_{j-1}+c_j[u,c_0]
=\mathbf 1_{j=0}I. \tag{2}
```

Here is the conversion to Tao's matrices, included to fix the order of the factors. On $E^n$ let $J$ be the lower shift with blocks $I$, $J_u$ the lower shift with blocks $u$, $V$ the diagonal with blocks $v$, and $U$ the upper shift with $U_{i,i+1}=iI$ for $1\le i\lt n$. For a column $b_i=c_{n-i}$, $1\le i\le n$, write $C_b$ for the matrix with last column $b$ and all other columns zero. Use the conventions $b_0=b_{n+1}=0$ and $`(bu)_i=b_i u`$. Set
```math
X_0=J+C_b,\qquad D_0=n(J_u+V)+U+n C_{bu}.
```
Then $[D_0,X_0]-I=C_r$ where
```math
r_i=n\left([v,b_i]+[u,b_{i-1}]+(i/n)b_{i+1}
             +b_i[u,b_n]-\mathbf 1_{i=n} I\right). \tag{3}
```
Indeed, $[U,J]$ has diagonal $I,\ldots,I,(1-n)I$ and $[J_u+V,J]=0$. The terms in column $n-1$ of $[J_u,C_b]+[C_{bu},J]$ cancel, leaving $[u,b_{i-1}]$ in column $n$. The remaining brackets with $C_b$ give exactly the other three nonconstant terms. Equation (2) makes $r_i=0$ for $i=2,\ldots,n$.

Suppose for some $0\lt \rho\le 1$ we have
```math
\|c_j\|\le 4\rho^{-(j+1)},\qquad 0\le j\le n-1. \tag{4}
```
Put $q=2/\rho$, $S_{ii}=q^{i-n}I$ with other entries zero, $X=SX_0S^{-1}$ and $D=SD_0S^{-1}$. The lower shifts scale by $q$, the upper shift by $q^{-1}$, and the norm of the conjugated last column of $C_b$ is at most
```math
\sum_{j=0}^{n-1}q^{-j}\|c_j\|\le 8/\rho.
```
The estimate acquires a factor $`\|u\|`$ for $C_{bu}$. Thus $`\|X\|=O_K(\rho^{-1})`$ and $`\|D\|=O_K(n\rho^{-1})`$. By (3) and (4), $`\|r_1\|=O_K(n\rho^{-n-1})`$. This sole error is in position $(1,n)$, so
```math
\|D\|\|X\|=O_K(n\rho^{-2}),\qquad
\|[D,X]-I\|=q^{1-n}\|r_1\|=O_K(n\rho^{-2}2^{-n}). \tag{5}
```

It remains to construct (1) with (4) for $\rho$ a positive constant depending on $K$ times $n^{-1/K}$.

## 2. Diagonalization on one finite block

Let $A=\operatorname{diag}(a_x)$ have distinct complex entries on a finite set. For a matrix $B$ on this set we seek
```math
(A+z B)G-\mathcal D G=G\Lambda,\qquad
G=I+\sum_{m=1}^n G_m z^m,\quad
\Lambda=A+\sum_{m=1}^n \Lambda_m z^m, \tag{6}
```
with every $\Lambda_m$ diagonal and every $G_m$ for $m\ge 1$ having zero diagonal. Put $G_0=I$ and set negative indices to zero. The coefficient equations are
```math
\begin{aligned}
\Lambda_m&=\operatorname{diag}(B G_{m-1}),\\[2pt]
(a_y-a_x)(G_m)_{xy}
&=\left(BG_{m-1}-t(m-2)G_{m-2}
  -\sum_{r=1}^{m-1}G_{m-r}\Lambda_r\right)_{xy}\qquad (x\ne y).
\end{aligned} \tag{7}
```
Here $\operatorname{diag}$ retains the diagonal as a matrix. The derivative makes no diagonal contribution, including at $m=2$ where its multiplier is zero. Equation (7) gives existence and uniqueness by induction.

**Cycle coefficient.** Regard $B_{xy}$ as the weight on an edge $y\to x$. Every monomial in $`(G_m)_{xy}`$ follows a directed walk from $y$ to $x$ of length at most $m$. Every monomial in $`(\Lambda_m)_{yy}`$ follows a closed walk at $y$ of length at most $m$. These statements follow together from (7). Multiplication by $B$ appends an edge, the derivative term preserves the walk while spending two degrees, and a factor $`(\Lambda_r)_{yy}`$ prepends a closed walk at $y$.

In particular a simple directed cycle $C$ of length $k\ge 2$ through $y$ contributes to $`(\Lambda_k)_{yy}`$ the term
```math
\frac{\prod_{e\in C} B_e}{\prod_{x\in C,\ x\ne y}(a_y-a_x)}. \tag{8}
```
Here the numerator ranges over the edges and the denominator over the other vertices. To see this, start the cycle at $y$. No derivative term can enter a walk of full length. No factor $\Lambda_r$ in the second line of (7) can occur, since it would return to $y$ before the end. Each successive off-diagonal step divides by $a_y-a_x$, and the final step in the first line of (7) closes the cycle. This accounts for the product exactly once.

**Uniform bound.** Suppose block sizes are bounded by $d$, the gaps between distinct labels are at least $\eta\gt 0$, and the maximum absolute row sum of $B$ is at most $M\ge 1$. We can take $\eta\le 1$. Then there is $L=L(d,\eta,M)$ independent of $n$ such that
```math
\|G_m\|,\ \|\Lambda_m\|\le L^m\qquad (1\le m\le n). \tag{9}
```
Indeed, use the maximum absolute row sum norm, and write $g_m$ for the norm of $G_m$ in that norm. The corresponding norm of $\Lambda_m$ is at most $Mg_{m-1}$. Since $|t(m-2)|\le 1$ for $1\le m\le n$, (7) gives
```math
g_m\le \eta^{-1}\left(g_{m-2}+M\sum_{i=0}^{m-1}g_i g_{m-1-i}\right).
```
With $C=(M+1)/\eta$, induction gives $g_m\le C^m T_m$, where $T_0=1$ and $T_m=\sum_{i=0}^{m-1}T_i T_{m-1-i}$ are the Catalan numbers. Here $T_{m-2}\le T_m$ for $m\ge 2$, and $T_m=\binom{2m}{m}/(m+1)\le4^m$. Passing to operator norm costs at most $\sqrt d$. Increasing $L$ gives (9).


## 3. Two partitions and a common diagonal

Fix $K\ge 1$ and choose an integer $M\ge 2(4K+4)^K$. A block has one center and $M$ arms of length $K$. Its noncentral positions are indexed by
```math
S=\{0,\ldots,M-1\}\times\{1,\ldots,K\}.
```
On arm $i$ the forward edges go from the center to $(i,1)$, then to $(i,2)$ and so on. Give these edges weight one. From each $(i,j)$ there is also a return edge to the center, with weight to be chosen. Write $C_{ij}$ for the simple cycle closed by this edge. It has length $j+1$.

The common vertex set is $`Z=\{0,1\}\times\mathbb N`$. Fix any bijection $\theta:S\times\mathbb N\to\mathbb N$. For each center $z=(b,r)$ use the vertices
```math
(1-b,\theta((i,j),r))\qquad ((i,j)\in S)
```
as its noncentral positions. Centers of color zero give the blocks of $v$, and centers of color one give the blocks of $w$. Each color gives a partition because $\theta$ is bijective. Each vertex is a center in one partition and occupies exactly one noncentral position in the other. Write $p(y)$ for the center of that other block and $(i_y,j_y)$ for the position of $y$ in it.

![A block with forward and return arrows and the two roles of one vertex](cycles.svg)

**Figure 1.** The left panel shows the three possible returns on one arm. The right panel follows a vertex from its role on one arm to its role as a center. The full construction uses the stated value of $M$. [Drawing code](draw.py)

Define $u$ on $\ell^2(Z)$ to be diagonal with real labels
```math
a_y=(-1)^b\left(2j_y+\frac{i_y}{M}\right),\qquad y=(b,r).
```
In each block, the center has the opposite sign from all arm vertices. All labels within that block are distinct. They belong to a finite common set. The gap between any two vertices of different depths in that block is at least one, counting the center as depth zero. All gaps are at most $4K+4$.

We apply (6) to each block on each side with these labels and the edge matrices just specified. Denote the two diagonal series by $\Lambda^v,\Lambda^w$. Our objective is
```math
\Delta:=\Lambda^v+z^2I-\Lambda^w=0\pmod{z^{K+2}}. \tag{10}
```
Here and below $z$ in a power series is the formal variable.

## 4. Matching the diagonal coefficients

The constant terms agree. Both linear coefficients vanish because there are no loops. Proceed from $j=1$ to $K$, adjusting all return weights at depth $j$ to match the coefficient of degree $j+1$.

In one block with center $c$, define
```math
P_{ij}(y)=\prod_{x\in C_{ij},\ x\ne y}(a_y-a_x).
```
To increase the diagonal coefficient of degree $j+1$ at $c$ by $s_c$, add to the return weight from $(i,j)$ the quantity
```math
\frac{s_c}{M}P_{ij}(c). \tag{11}
```
Indeed, a closed walk using that return must first reach depth $j$ from the center, up to cyclic rotation. It has length at least $j+1$, and equality forces the simple cycle $C_{ij}$. Consequently no earlier diagonal coefficient changes. At degree $j+1$, (8) gives $s_c/M$ from each arm at the center and a change of $h_y s_c$ at a noncentral position $y$, where
```math
h_y=
\begin{cases}
P_{ij}(c)/(M P_{ij}(y)),&y\in C_{ij},\ y\ne c,\\[2pt]
0,&\text{if the depth of }y\text{ exceeds }j .
\end{cases}
```
In the first case use the unique arm $i$ containing $y$. The vertices on a single cycle have distinct depths. Hence $|P_{ij}(y)|\ge 1$ and $|P_{ij}(c)|\le(4K+4)^j$. Both the multiplier in (11) and $|h_y|$ are bounded in absolute value by $1/2$.

Let $e_y$ be the current coefficient of degree $j+1$ in $\Delta$ at $y$, before this adjustment. Define $\sigma_y=(-1)^b$ for $y=(b,r)$. After the adjustment the coefficient is
```math
e_y+\sigma_y(s_y-h_y s_{p(y)}).
```
The map on bounded real families given by
```math
(Ts)_y=h_y s_{p(y)}-\sigma_y e_y \tag{12}
```
contracts distances in the supremum norm by at least a factor of two. It has a fixed point with $\sup_y |s_y|\le 2\sup_y|e_y|$. This works even if the parent map has cycles.

To justify boundedness, start with all return weights zero. If the current weights are bounded by a constant depending only on $K$, then so are the coefficients up to degree $K+1$ by (7), since the blocks have fixed finite size and $0\lt t\le 1$. This bounds $e$ and thus $s$. Formula (11) preserves boundedness with a new constant depending only on $K$. There are just $K$ stages. The resulting $v,w$ are bounded direct sums with norms $O_K(1)$, and (10) holds.

Applying (9) to the completed blocks gives a common constant $L=L_K\ge 1$ bounding the positive-degree coefficients of $G^v,G^w,\Lambda^v,\Lambda^w$ by $L^m$ in degree $m$ through degree $n$. The diagonal series all refer to the same vertex basis. This is where we use the common diagonal $u$ and the two different partitions.

## 5. Removing the remaining diagonal discrepancy

Write $\Delta=\sum_{j=K+2}^n\Delta_j z^j$. Define the diagonal polynomials in the truncated ring
```math
P=n\sum_{j=K+2}^n\frac{\Delta_j}{j-2} z^{j-2},\qquad R=\exp P .
```
The exponential is a finite sum in the quotient since $P$ has zero constant term. We have $\mathcal D P=\Delta$ and $\mathcal D R=\Delta R$ since the coefficients are diagonal. Let
```math
F=G^v R (G^w)^{-1}.
```
All inverses exist because the constant terms are $I$. To verify (1), use (6) and the product rule to compute
```math
\begin{aligned}
(u+zv+z^2 I)G^vR-\mathcal D(G^vR)
 &=G^v\big((\Lambda^v+z^2 I)R-\Delta R\big)\\[2pt]
 &=G^vR\Lambda^w .
\end{aligned}
```
Substituting $G^vR=F G^w$ and using (6) for $w$ gives (1) by right cancellation.

For $Y=\sum_{j=0}^n Y_j z^j$ use the submultiplicative norm $`\|Y\|_\rho=\sum_j\rho^j\|Y_j\|`$. Choose $L=L_K\ge 1$ as at the end of Section 4 and put
```math
\rho=\frac{1}{8L^3}n^{-1/K}.
```
Both $`\|G^v-I\|_\rho`$ and $`\|G^w-I\|_\rho`$ are bounded by $L\rho/(1-L\rho)\le 1/7$. For $j\gt K+1$ we have $`\|\Delta_j\|\le 2L^j`$. Consequently
```math
\|P\|_\rho\le \frac{2n L^2(L\rho)^{K}}{1-L\rho}\le 1.
```
By the geometric series for $(G^w)^{-1}$ we have $`\|(G^w)^{-1}\|_\rho\le7/6`$. Thus $`\|R\|_\rho\le e`$ and $`\|F\|_\rho\le(8/7)e(7/6)\lt 4`$. This is (4).

**How the formalization handles series.** Lean uses full formal series. At each fixed degree the coefficients are bounded operators by (7). The stronger geometric bound is needed only up to the degrees used in the estimate. Set $d=z^{-2}\Delta$ so $d_0=\cdots=d_{K-1}=0$. The diagonal factor is computed by the recurrence
```math
R_0=I,\qquad R_m=\frac{n}{m}\sum_{i=0}^{m-1}R_i d_{m-i}\quad(m\ge1).
```
This gives the same differential equation without using an exponential of operators. For $p\ge 1$ with $n\le p^K$ and $j\ge K$ we have $n\le p^j$. Thus the factor $n$ in the recurrence is absorbed by multiplying the geometric growth rate by $p$. The [growth estimates](lean/C85/Growth.lean) use the finite identity
```math
\sum_{i=0}^{m-1}(2B)^i B^{m-i}+B^m=(2B)^m
```
for this recurrence, multiplication and right division. They give a bound of the form $`\|F_m\|\le(C_K p)^m`$ through degree $n$. The [quantitative theorem](lean/C85/Quantitative.lean) uses a similarity ratio $2C_Kp$.

## 6. Conclusion

The construction on $E^n$ gives by (5)
```math
\|D\|\|X\|\le C_K n^{1+2/K},\qquad
\|[D,X]-I\|\le C_K n^{1+2/K}2^{-n}.
```
For a general infinite-dimensional $H$, tensor these operators with $I_H$ and use a unitary $E^n\otimes H\simeq H$. Indeed $E^n$ has a countably infinite orthonormal basis, and multiplying an infinite basis cardinal by $\aleph_0$ leaves it unchanged. Amplification preserves the operator norms.

For each fixed $K$, take $n=\lceil32\log(1/\varepsilon)\rceil$ for sufficiently small $\varepsilon$. Then $C_K n^{1+2/K}2^{-n}\le\varepsilon$. This proves the asserted upper bound.

For completeness, Popa's lower bound follows by rescaling a feasible pair so that $`\|D\|=1`$ and $`\|X\|=M`$ is the original norm product. Such rescaling is possible for $\varepsilon\lt 1$. Expanding $[D^j,X]$ as a sum of $j$ terms with one factor $[D,X]$ shows that
```math
\|[D^j,X]-jD^{j-1}\|\le j\varepsilon,\qquad
\|D^{j-1}\|\le\varepsilon+\frac{2M}{j}\|D^j\|.
```
Iteration gives $1\le\varepsilon\sum_{j=0}^{N-1}(2M)^j/j!+(2M)^N/N!$ for every $N$. Hence $1\le\varepsilon e^{2M}$.

Taking the limsup for each fixed $K$ now gives $1\le C_{85}\le 1+2/K$. Taking the infimum over $K$ proves the theorem. $\square$

## Context and checks

- The lower estimate is due to Sorin Popa, *On commutators in properly infinite W\*-algebras* (1982). See also [Terence Tao, *Commutators close to the identity*](https://arxiv.org/abs/1805.11131), Theorem 0.1. The block matrices in Section 1 adapt Tao's construction.
- [Zach Sparks, *Commutators close to the identity. An exponent-two bound*](https://github.com/zpsparks2026/optimizationproblems/blob/8c5434b0dcdcebb1643a5a5bbbdc24d02e2682a9/falsifai-research/c85a-exponent-two/PROOF.md) gives the previous catalogue upper exponent using the same block framework. The argument here replaces the norm estimate for a nonlinear fixed point with finite-block diagonalization and cycle matching.
- The formalization reuses the block identities and Hilbert-space lemmas from [Jacob’s exponent-three formalization](https://github.com/Jac0xb/c85a-norm-bound-lean/tree/7c12274da164abad86083eacdfd0a8f87063189d). The [replay guide](lean/README.md) describes the source and changes.
- The [finite arithmetic checks](checks.py) test intermediate identities and the conversion back to block matrices. The tests use two prime fields and retain the error at the boundary of the finite tree. The finite tests use small examples. Sections 2–5 give the uniform estimates and the infinite construction. Run `uv run --no-project checks.py` from this folder to reproduce them.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
