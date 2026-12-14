# A cutoff of 200,000 for the Erdős–Gyárfás balanced-coloring problem

[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026 · [Lean theorem](lean/Bound.lean) · [Replay instructions](lean/README.md)

**Theorem.** Let $`r\ge 200\,000`$ be an integer. In every coloring of the edges of $`K_{r^2+1}`$ with $r$ colors, there are $r+1$ vertices whose edges omit a color.

Thus the least uniform cutoff [C101a](https://teorth.github.io/optimizationproblems/constants/101a.html) is at most $`200\,000`$. The conjecture is that the cutoff is $3$. This argument makes no assertion about individual smaller orders.

**Verification.** I checked the full argument locally in Lean 4.36.0. [Balanced200.cutoff](lean/Bound.lean) proves the bound for the least uniform threshold. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The proof includes the [partition lemma](partition.md) and all 18 cases of the [parameter table](cases.txt). Two separate programs check the arithmetic using [endpoint comparisons](verify.py) and [interval subdivision](audit.py). Independent review is pending.

## What changes

The starting point is [Robert Sneiderman's proof for 2,980,000](https://github.com/Robby955/erdos-617-fixed-cases/blob/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000/PROOF.md). I retain the pivot rows, the use of a partition with pair penalties, and the accounting for missing edges. Three changes drive the new bound.

1. I use a capacitated matching to choose replacements for a pivot. Different vertices can have very different lists. What matters is the largest total load placed on any one replacement.
2. I randomly include whole rows with probabilities given by these loads. A single application of Turán's theorem then counts interactions with the remaining set and interactions between the rows. In the final extension this cancels a term measuring the density of the remaining set.
3. I average the endpoint costs over the missing edges left after paying for some of them. For one remaining edge, the **sum** of the two costs is bounded by the threshold previously used for each endpoint.

## 1. A line and a second color

Suppose every $r+1$ vertices see all colors. Each color graph has both independence number and clique number at most $r$. Write $n=r^2+1$. In a least frequent color, the graph $J$ has $`2|E(J)|\le rn`$.

Here is the weighted argument for finding a monochromatic clique of size $r$, as used by Sneiderman. Maximize

```math
r\sum_x (2w_x-w_x^2)-2\sum_{xy\in E(J)}w_xw_y
```

over the unit cube. At a positive coordinate the maximum satisfies $`rw_x+\sum_{y\sim x}w_y=r`$, including the case $`w_x=1`$. Multiplication by $`w_x`$ and summation gives maximum value $`r\sum_x w_x`$. Testing $`w_x=1/2`$ gives $`2\sum_xw_x\ge n`$.

Take an independent set of maximum cardinality in the positive support and break ties by maximum total weight. Each positive vertex is in the closed neighborhood of at least one chosen center. Those covered by just the center $i$ form a clique, since a nonadjacent pair could replace $i$. Each has weight at most $`w_i`$ by the tie rule. If there is no clique of size $r$, summing the weights in the closed neighborhoods and counting each private vertex a second time costs at most

```math
w_i+\sum_{y\sim i} w_y+(r-1)w_i=r
```

per center. This gives $`n\le 2\sum w_x\le r^2`$, impossible.

Fix such a monochromatic clique with vertices $`f_1,\ldots,f_r`$. Each outside vertex sees the other $r-1$ colors on its $r$ edges to this clique. At most one of those colors occurs twice. Choose among these colors one with the fewest repetitions, and let $G$ be its graph. The number $t$ of vertices seeing it twice is at most $`\lfloor(r^2-r+1)/(r-1)\rfloor=r`$.

All neighborhoods below are in $G$, with $N[x]$ closed. The **support** of $x$ consists of the indices $i$ such that $`f_i\in N[x]`$. A vertex of support size two is a **double**. The vertices of support $`\{i\}`$ form a clique $`C_i`$ containing $`f_i`$, since two nonadjacent ones could replace $`f_i`$ in the independent set of pivots.

## 2. Mass and a weighted inequality

Set $`\rho=1/r`$ and $`e=1/200\,000`$. A vertex has mass $`\rho`$, and an unordered pair has mass $`\rho^2`$. Write $`u(S)=\rho |S|`$, $W(S)$ for the mass of nonedges inside $S$, and $E(S,T)$ for the mass of edges between disjoint sets. Define

```math
\Phi(S)=2u(S)-u(S)^2+2W(S).
```

We will use

```math
W(S)\ge(1-\rho)(u(S)-1). \tag{1}
```

Each other color has at least $`|S|-r`$ edges on $S$, by deleting an endpoint of each of its edges. More generally if $u(S)=l+z$ for an integer $`1\le l\le r`$, Turán's theorem in the complement of each other color gives lower bounds $`r\binom l2+rz(l-1)`$ and $`r\binom l2+rzl`$ on its number of edges. These are the two supporting lines of the piecewise linear balanced-clique count at $rl$ vertices, valid for all $z$. Substitution yields

```math
\Phi(S)\ge l-z^2-\rho l(l-1)
+\begin{cases}2z(1-\rho l)&z\ge0,\\-2\rho z(l-1)&z<0.\end{cases} \tag{2}
```

Both corrections are nonnegative. Write $`a_i=1-u(C_i)\ge0`$. Then $`\sum_i a_i=(t-1)\rho<1`$. Applying (1) to two cliques gives

```math
E(C_i,C_j)\le a_i a_j+\rho(1-a_i-a_j).
```

We record the main averaging step. Let $Y$ be disjoint from some of the cliques, with $u(Y)=k+d$, $`\Phi(Y)=k+\beta`$, where $`k\ge1`$ and there are at most $r-k$ cliques under consideration. Let $`g_i=E(C_i,Y)`$ and $`e_{ih}=E(C_i,C_h)`$. For arbitrary weights $`0\le y_i\le1`$ on these cliques put

```math
\mathcal T(y)=\sum_i y_i g_i+\sum_{i<h} y_i y_h e_{ih}.
```

Then

```math
2\mathcal T(y)\le \beta+
\left(d-\sum_i y_i a_i\right)^2+
\rho\left(k+\sum_i y_i\right)^2. \tag{3}
```

Indeed, add each clique independently to $Y$ with probability $`y_i`$. For the chosen set $I$, the potential of the union is $`k+\beta+\sum_{i\in I}(1-a_i^2)`$ minus twice the cross-edge mass. Use (2) with $`l=k+|I|`$ and $`z=d-\sum_{i\in I}a_i`$. The variance in $z^2$ is at most $`\sum_i y_i a_i^2`$ and cancels against the clique costs. Also $`\mathbb E[l(l-1)]\le(\mathbb E l)^2`$. Taking expectations proves (3).

## 3. Choosing rows and assigning doubles

The 18 rows of [cases.txt](cases.txt) supply $`N,a,m,w,\sigma,V,\lambda,q,x`$ in that order. All decimals represent exact rationals. Order the pivot indices by nonincreasing deficit $`a_i`$. Use the first case in which the deficit of rank $N+1$ is at most $a$. For a case with earlier rows indexed by $h$, put

```math
\Delta=1-\sum_{h\ \mathrm{earlier}}(N_h-N_{h-1})a_h,\qquad N_0=-1
```

where case numbering starts at one. Each failed test spends more than its displayed summand on the ranks $`N_{h-1}+2`$ through $`N_h+1`$. The full sum is $`1.0080291>1`$, so a case succeeds. The first $N$ indices contain the earlier rank blocks. Thus the remaining deficits sum to at most $`\Delta`$. This use of ranks allows the thresholds $a$ to vary in either direction.

Among sets containing the first $N$ indices, choose $H$ maximizing the mass of doubles with both indices in $H$ minus $`m|H|`$. Call its indices heavy and the others light. Put $`k=|H|=N+l`$ and $K=N+1/m$. At least $lm$ mass of doubles is internal to $H$, by comparison with the initial set. Thus $`k\le K`$. Each light index occurs with a heavy one on doubles of mass at most $m$, by maximality. From now on indices $i,h$ outside explicit heavy parts are light. Put $`A=\sum_i a_i\le\Delta`$ and $`g=a^2+e<w^2`$.

For $y$ outside $`C_i`$ write $`c_i(y)=u(C_i\cap N[y])`$ and call $`1-a_i-c_i(y)`$ its missed mass there. If each member of a set of mass $s$ outside $`C_i`$ misses at most $z$ there, adjoining them to $`C_i`$ in (1) gives

```math
s(1-z-\rho/2-s/2)\le (1-\rho)a_i. \tag{4}
```

Put $`p_0=0.56a+e`$, $p=1.1a+e$, $`P=1/(1-w-p_0)`$. For $`(Z,p')=(w,p_0),(V,p)`$ the checker verifies $`(2p'-2e)(1-Z-p')>a`$. If $`z\le Z`$, a set of mass greater than $2p'-2e$ would contain a subset of mass in $(2p'-2e,2p'-e]$, contradicting (4). Consequently $`s\le a_i/(1-z-p')`$.

Allow $`\lfloor rPa_i\rfloor`$ extra vertices at $`C_i`$. A double on two light indices misses mass less than $w$ in at least one of the two cliques. Otherwise the two missed lists have product mass at least $`w^2>e_{ih}`$ and contain a nonadjacent pair across the lists. This pair, the double and the untouched pivots would be independent. Assign the double to such a row. By (4) all these assignments fit. At each light row use any remaining places for doubles supported there and at a heavy index, in order of increasing missed mass, stopping before it exceeds $V$.

Write $`P_i`$ for the assigned set, $`p_i=u(P_i)\le Pa_i`$, $`B_i=C_i\cup P_i`$ and $Y$ for the complement of the $`B_i`$. Write $u(Y)=k+d$ and $`\Phi(Y)=k+\beta`$. Then

```math
d=\rho+A-\sum_i p_i,\qquad -\eta\le d\le1,\qquad \eta=(P-1)\Delta.
```

Each member of $Y$ has at most one light index in its support. When present, denote it by $i(y)$ and the corresponding missed mass by $`b_y`$. All points with $`b_y\le w`$ would have fitted, so $`b_y>w`$. Let $`m_i`$ be the mass with $i(y)=i$. The internal doubles, assigned doubles and remaining doubles are disjoint, so

```math
m_i\le m,\qquad A+\sum_i m_i\le1-lm+d. \tag{5}
```

For $`w\le z\le V`$ the mass with $i(y)=i$ and $`b_y\le z`$ satisfies

```math
F_i(z)\le a_i\frac{z+p}{1-z-p}. \tag{6}
```

If this mass is positive, the allowance was filled with points missing at most $z$, including any earlier light-light assignments. The filled mass is at least $`a_i`$ since $`ra_i`$ is integral. Apply (4) to the union with the unassigned points in question and subtract at least $`a_i`$.

## 4. Replacement choices by fractional matching

There are three applications, indexed by $j=0,1,2$. Set $`v=j\lambda<V`$. At each light row we may forbid up to mass $v$ inside $`C_i`$ in advance. For a point $y$ with $i(y)=i$ we want a probability distribution on the remaining members of $`C_i\setminus N[y]`$. We can retain a fraction $`s_y\in[0,1]`$ of each point, with a distribution $`\pi_y`$ required only for $`s_y>0`$. Points without a light index have $`s_y=1`$ and do not need a replacement.

Define

```math
b_j^*=\frac1{V-v},\qquad
h_0=\max_{z\in\{w,V\}}\frac{z+p}{z(1-z-p)},\qquad
h_j=\frac1{(1-p-V)(1-p-v)}\quad(j=1,2),
```

```math
M_i=\max(h_j a_i,b_j^*m_i),\quad M_j^*=\max(h_j a,b_j^*m),\quad
D_0=0,\quad D_j=\Delta\frac{v+p}{1-v-p}\quad(j=1,2).
```

Here $`M_i`$ depends on the application $j$. The following two bounds hold simultaneously.

```math
\rho\sum_{y\in Y}(1-s_y)\le D_j,\qquad
\sum_{y:\ i(y)=i}s_y\pi_y(z)\le M_i
\quad(z\in C_i). \tag{7}
```

To prove this, give each left vertex $y$ unit supply and each available right vertex capacity $`M_i`$. Join $y$ to its allowed options. By max-flow min-cut the unmatched supply is the maximum over subsets $S$ of the left side of $`|S|-M_i|\Gamma(S)|`$, including the empty set. Indeed use a source of unit capacity to each left vertex, arcs of capacity greater than the total supply between the sides and capacity $`M_i`$ from each right vertex to the sink. Normalize the flow from each served vertex to obtain $`\pi_y`$.

For nonempty $S$ let $`z=\max_{y\in S} b_y`$. The union of the available lists has mass at least $`(z-v)_+`$. For $`z>V`$ this already serves the mass bound $`m_i`$. For $`z\le V`$, (6) bounds $u(S)$. When $j=0$, the maximum defining $`h_0`$ bounds the ratio on the entire interval, since $`h_0 z(1-z-p)-(z+p)`$ is concave and nonnegative at the endpoints. Thus every point is served. When $`j>0`$, use

```math
\frac{z+p}{1-z-p}\le\frac{v+p}{1-v-p}+h_j(z-v)_+.
```

For $`z\ge v`$ this follows by subtracting the fractions, and for $`z<v`$ by monotonicity. Hence at most $`a_i(v+p)/(1-v-p)`$ mass is lost at row $i$. Sum over the rows to obtain (7). Fractions are used as sampling weights throughout.

For $`u\ge\max(d,0)`$ put

```math
Q_j(u)=b_j^*(1+u)+(h_j-b_j^*)_+\Delta,\qquad
L=6.1,\quad L_0=L,\quad L_1=L_2=1,
```

```math
c_j^*=L_j\max(h_j,b_j^*),\qquad
T_j(u)=N+j+\max(1/m,c_j^*)+c_j^*u.
```

By (5), $`\sum_i M_i\le Q_j(u)`$. Also $`L_j\sum M_i\le c_j^*(1-lm+u)`$. Maximizing the affine expression after adding $k=N+l$ over $`0\le l\le1/m`$ gives

```math
k+j+L_j\sum_i M_i\le T_j(u). \tag{8}
```

Adding a heavy row uses some of the doubles that could otherwise require replacements.

The [Lean matching lemma](lean/New617/Flow.lean) gives a direct construction. Process points in order of increasing missed mass. At each point, distribute up to one unit of demand proportionally to the unused capacities on its available list. If all the remaining capacity on that list is used, the total demand served so far is at least the original capacity of the list, even when earlier points used different lists. The prefix estimate above then bounds the total unmet demand. A fully served point leaves the unmet demand unchanged.

## 5. Recovering the heavy parts

Use (7) with $j=0$, so every point is fully served. For distinct $`y,z\in Y`$ let $`\omega_{yz}`$ be the sum of three probabilities.

- A replacement for $y$ is adjacent to $z$.
- A replacement for $z$ is adjacent to $y$.
- The two independently drawn replacements are adjacent, counted only when their rows differ.

Use zero for any term requiring an undefined replacement. Put $`\omega_{yy}=0`$ and $`\Omega=\rho^2\sum_{\{y,z\}\subset Y}\omega_{yz}`$, summing over unordered pairs.

Every independent $`I\subseteq Y`$ satisfies $`|I|-\sum_{\{y,z\}\subset I}\omega_{yz}\le k`$. Indeed keep the pivot in each light row absent from the supports of $I$. For each other light row choose one witness in $I$ supported there and draw its replacement. Witnesses for different rows are distinct. Kept pivots do not conflict with these choices or $I$. The expected number of conflicting pairs is at most the penalty sum. Deleting an endpoint of each conflict leaves an independent set of size at most $r$.

By the column loads in (7), the two directional probabilities together contribute at most $`\sum M_i g_i`$ to $`\Omega`$. The third contributes at most $`\sum_{i<h}M_iM_h e_{ih}`$. For example, the contributions at an edge between rows are bounded by the product of the two column loads. The checker gives $`LM_i\le1`$. Since $`L\ge1`$, (3) applied with $`y_i=LM_i`$ yields

```math
2L\Omega\le2\mathcal T(LM)
\le\beta+\left(d-L\sum_i M_i a_i\right)^2
+\rho\left(k+L\sum_i M_i\right)^2. \tag{9}
```

The [partition lemma](partition.md) first gives $`\beta\le4\Omega`$. For $`d\ge0`$ the last two terms of (9) are bounded by

```math
J(d)=\max(d,aLQ_0(d))^2+eT_0(d)^2.
```

It follows that $`\beta\le 2J(d)/(L-2)`$. But (2) gives $`\beta\ge2d-d^2-eK(K+1)`$ for $`0\le d\le1`$. The difference

```math
2d-d^2-eK(K+1)-2J(d)/(L-2)
```

is concave and strictly positive at $x,1$ by the certificate. Thus $`d<x\le0.043`$. Put

```math
\delta=\max\left((\eta+aLQ_0(0))^2+eT_0(0)^2,J(x)\right),
\qquad U=\delta/2,\quad \bar\beta=2\delta/(L-2).
```

The first expression covers $`d<0`$, and $J$ is increasing on $[0,1]$. Consequently $`2L\Omega-\beta\le\delta\le0.068`$ and $`\beta\le\bar\beta`$.

The second part of the partition lemma now gives $k$ parts of $Y$ with total internal nonedge mass at most $U$. Among all partitions into $k$ labeled parts, allowing empty parts, minimize that mass. Write $`H_j`$ for the parts, $`z_j=u(H_j)-1`$, $`\mu_j=W(H_j)`$ and $`\mu=\sum_j\mu_j`$. In this paragraph $j$ indexes parts. Put

```math
p_+=U/(1-e),\qquad p_-=p_++\eta.
```

By (1), $`\sum_j(z_j)_+\le p_+`$ and $`\sum_j(-z_j)_+\le p_-<1`$ since $`\sum_j z_j=d`$. So all parts are nonempty and any two have combined mass at least $`2-p_-`$. If $X$ is the mass of edges between different heavy parts, expansion of $`\Phi(Y)`$ gives

```math
2X=2\mu-\beta-\sum_j z_j^2. \tag{10}
```

## 6. Counting missing edges in the rows

Our $r$ primary rows are the light $`B_i`$ and the heavy $`H_j`$. For a vertex $y$ let $A(y)$ denote the mass it misses in its own primary row, excluding itself. In a light row, a member of $`C_i`$ misses at most $`p_i`$, and an assigned point misses at most its missed mass in $`C_i`$ plus $`p_i`$. In a heavy part, $y$ misses at least $A(y)$ in every other heavy part, by minimality under moving just $y$.

A vertex can earn credit at any row other than its own. Let

```math
\xi=q/2+a(P-1)+e,\qquad \theta=\lambda-\xi-e,
```

```math
\gamma=\max\left(p_++e,\frac{U+\eta}{2\sigma-e}-\eta+2e\right).
```

At a light row it earns $`c_i(y)-\xi`$ if $`c_i(y)\ge\lambda`$. At a heavy row put $`c'_j(y)=u(H_j\cap N[y])`$. It earns $`c'_j(y)-\gamma`$ if $`c'_j(y)\ge\sigma+\gamma`$. All other credits are zero. Call a vertex earning credit at a row an arrival there and let $F(y)$ be its total credit. We have $`0<\theta<\sigma`$.

We claim that the mass $`W_0`$ of nonedges within the primary rows satisfies

```math
W_0\ge (1-\rho)\rho+\rho\sum_y F(y). \tag{11}
```

For a light row, adjoining any mass $s$ of its arrivals to $`C_i`$ gives, by (1),

```math
s(\lambda+a_i-\rho/2-s/2)\le (1-\rho)a_i.
```

If the arrival mass exceeded $q$, take a subset of mass in $`(q,q+\rho]`$. The inequality is weakest at $`a_i=a`$ since $`q+e<1-e`$, and $`q(\lambda+a-e-q/2)>a`$ gives a contradiction. Thus for an arrival the mass of nonneighbors in $`B_i`$, plus half its possible nonneighbors among the other arrivals, is at most

```math
1-a_i-c_i(y)+p_i+(q-\rho)/2\le1-\rho-(c_i(y)-\xi).
```

For a heavy row with $`z=z_j`$, any mass $s$ of arrivals satisfies

```math
s(\sigma+\gamma-z-\rho/2-s/2)\le\mu_j-(1-\rho)z.
```

If the total arrival mass is greater than $`2(\gamma-z)-\rho>0`$, choose a subset just above this threshold, by at most $`\rho`$. The left side is then at least $`(2(\gamma-z)-e)(\sigma-e/2)`$. At $`z=-\eta`$ this exceeds $`U+\eta`$ by the certificate. For $`z\ge-\eta`$ it exceeds $`U-(1-\rho)z`$ throughout, since $`2\sigma-e<1-\rho`$. For $`z<-\eta`$ the other rows consume at least $`(1-\rho)(-\eta-z)`$ of the budget $U$, so the right side is at most $`U+\eta`$. This proves the arrival cap. As a result each arrival contributes at most $`1-\rho-(c'_j(y)-\gamma)`$ missing mass, with the same half count for the other arrivals.

Apply (1) to each row together with its arrivals. The primary rows have total mass $`r+\rho`$. The bounds just proved cancel the contributions $`(1-\rho)`$ times the arrival masses and leave their credits. This proves (11).

## 7. Extending one or two prescribed vertices

Call $y$ deficient if $`F(y)<A(y)`$. We will exclude two possibilities, in this order.

1. A deficient vertex with $`A(y)\ge\sigma`$.
2. Two nonadjacent deficient vertices in the same row, with combined credit less than $`\sigma`$.

Prescribe the indicated set $R$ of $j=1$ or $2$ vertices. In the first case we need a representative from every primary row. In the second we need every row except the common row. In both cases success would give $r+1$ independent vertices.

**The sampling rule.** Let $S$ be the required light indices in the supports of $R$. There are at most $j$. A member of $Y$ has at most one light support, and in the two-point case with a light common row its own index is exempt. In the one-point case a light vertex with $`A(y)\ge\sigma`$ can only be an assigned light-heavy double, since $`w+aP<\sigma`$.

For each required light row outside $S$, block in advance up to $`\lfloor\lambda r\rfloor`$ neighbors in $`C_i`$ of each prescribed vertex, using the full quota when available. Use (7) with these blocked positions and with no blocks needed in the other rows. In each required heavy part independently choose a vertex outside $`N[R]=\bigcup_{y\in R} N[y]`$ with weights $`s_y`$ from (7). Call each list mass the sum of its weights times $`\rho`$. Write $`D,E>0`$, $`D\le E`$, for bounds such that each list has mass at least $D$ and each pair of lists has combined mass at least $D+E$. Any two then have product at least $DE$ by expanding $`(u_1-D)(u_2-D)\ge0`$.

In each row of $S$ choose independently and uniformly in $`C_i\setminus N[R]`$, with list mass at least $`f>0`$. In the remaining required light rows keep the pivot unless a chosen heavy representative is supported there. In that event designate one such representative as witness, and draw its replacement from $`\pi_y`$, independently conditional on the heavy choices. No kept pivot can create a conflict.

**The joint cost.** Use weights $`y_i=1`$ on $S$, $`y_i=M_i`$ on the other required light rows, and zero on exempt rows. These are at most one. By (3), (8) and (10),

```math
X+\mathcal T(y)\le
C_j^*:= U+\tfrac12\left(\max(x,\eta+a(Q_j(x)+j))^2+eT_j(x)^2\right). \tag{12}
```

The terms in $`\beta`$ cancel. In addition, (3) on a single light row gives

```math
g_i\le G:=\tfrac12\left(\bar\beta+\max(\eta+a,x)^2+e(K+2)^2\right).
```

With one row in $S$, its terms in $`\mathcal T(y)`$ total at most $`W_*=G+gQ_1(x)`$ for the one-point application.

To see how these costs enter the probability estimate, a particular heavy candidate has probability at most $`\rho s_y/D`$. Two distinct candidates have joint probability at most $`\rho^2s_y s_z/(DE)`$, including zero for candidates in one part. A particular vertex in a row of $S$ has probability at most $`\rho/f`$.

- Heavy-heavy conflicts cost at most $X/(DE)$. A witness and any **other** heavy choice contribute at most $`M_i g_i/(DE)`$ after summing at the witness row $i$. Its own replacement avoids the witness. Two different witness rows contribute at most $`M_iM_h e_{ih}/(DE)`$.
- A row in $S$ contributes at most $`g_i/(Df)`$ against the heavy choices and $`M_h e_{ih}/(Df)`$ against a witness row $h$. Two rows of $S$ cost at most $g/f^2$.
- For the witness estimates we may sum over all potential witnesses instead of just the designated one. This only enlarges nonnegative sums. Conditional replacement probabilities then sum using (7). In particular the two-witness estimate uses distinct heavy candidates because each has at most one light support.

It remains to bound conflicts with $R$. Each prescribed point has zero residual contact at a witness row if $`c_i\le\lambda`$. Otherwise the unblocked contact mass is at most $`c_i-\lambda+\rho`$, which is at most its credit there minus $`\theta`$. These witness rows are always outside the prescribed point's own primary row. Thus the sum of residual contacts over rows and prescribed points is at most

```math
\left(\sum_{y\in R}F(y)-\theta\right)_+.
```

Indeed if the sum is positive at least one deduction applies. Multiplying by $`M_j^*/D`$ bounds the remaining conflict probability, by the one-candidate estimate and (7).

**One point.** Write $`z=A(y)\ge\sigma`$, $`b=1-p_- -\gamma`$ and $`c=1-a-\xi`$. The contacts in other heavy rows are at most $`z+\gamma`$, and those in other light cliques are at most $`z+\xi`$, by deficiency and the thresholds. The quantities $`D_j`$ in (7) bound the loss over all lists combined.

For a point in $Y$, the list in its own heavy part has mass $z$ before the matching loss. Each other heavy list starts at least $`\max(z,b-z)`$ by the move bound and the credit bound. At a light support, if present, the missed mass is greater than $w$. We may therefore use

```math
D=z-D_1,\qquad E=\max(z,b-z),\qquad f=\max(w,c-z).
```

For an assigned point of a light row we have $`z\le V+aP`$. Its only light support is its own row and its missed mass there is at least $z-aP$. Use

```math
E=b-z,\qquad D=E-D_1,\qquad f=z-aP.
```

In each case the total loss on any pair of heavy lists is at most $`D_1`$, as needed. From (12) the probability of any conflict is at most

```math
\frac1D\left(\frac{C_1^*}{E}
+W_*\max(0,1/f-1/E)+M_1^*(z-\theta)\right). \tag{13}
```

Here the extra term with $`W_*`$ pays the difference in denominators for terms involving $S$. The certificate checks $`C_1^*\ge W_*`$. On intervals where $E$ and $f$ are affine, the expression in parentheses is the maximum of two convex functions, since the reciprocal coefficients are nonnegative. Subtracting $D$ preserves convexity there. It suffices to test the endpoints $`\sigma,b/2,c-w,1+p_+`$ for a heavy point and $`\sigma,V+aP`$ for a light point. These are in the indicated orders. All lists have positive lower bounds and (13) is strictly below one. This excludes the first possibility.

**Two points.** The first step gives $`A(y)<\sigma`$ for both points. In each required heavy part their combined contacts are at most $`2(\sigma+\gamma)`$. In a required light clique, if either earns credit its contact is its credit plus $`\xi`$. An uncredited contact is at most $`\lambda`$. Since the combined credit is less than $`\sigma`$ and $`\lambda-\xi\le\sigma`$, their combined contacts are at most $`\sigma+\xi+\lambda`$, including when neither earns credit.

Use

```math
E=1-2(\sigma+\gamma),\qquad D=E-p_--D_2,\qquad f=1-a-\sigma-\xi-\lambda.
```

The total negative size deviation over any two heavy parts is at most $`p_-`$, and the total matching loss at most $`D_2`$. Using the smaller of $E,f$ for the terms involving heavy choices in (12), and paying separately for the possible pair of rows in $S$, bounds the probability of a conflict by

```math
\frac1D\left(\frac{C_2^*}{\min(E,f)}+M_2^*(\sigma-\theta)\right)+\frac{g}{f^2}. \tag{14}
```

The checker gives positive list bounds and a value strictly below one. This excludes the second possibility.

## 8. Why the second pair must exist

Delete from consideration every within-row nonedge with a nondeficient endpoint. Charge each deleted pair once to such an endpoint. The cost charged at a vertex is at most $`\rho A(y)\le\rho F(y)`$. By (11), the remaining pairs form a set $`\mathcal M`$ of mass $`W'=\rho^2|\mathcal M|`$ strictly greater than $`\rho\sum_{y\ \mathrm{deficient}} F(y)`$. In particular $`W'>0`$. Let $A'(y)$ be the mass of its neighbors in this missing-pair graph. At every deficient vertex $`A'(y)\le A(y)<\sigma`$. Hence

```math
\rho^2\sum_{\{y,z\}\in\mathcal M}(F(y)+F(z))
=\rho\sum_{y\ \mathrm{deficient}} A'(y)F(y)
<\sigma W'.
```

Some remaining pair has combined credit less than $`\sigma`$, exactly the second possibility excluded above. This proves the theorem.

### How the formal proof charges a pair

The [Lean argument](lean/New617/Close.lean) uses the equivalent fractional charge. Give a nondeficient endpoint weight $1$ and a deficient one weight $`F(y)/\sigma`$. If the second possibility never occurs, the weights on every missing pair sum to at least $1$. For each endpoint the weight times its missed mass is at most $F(y)$, using the first exclusion in the deficient case. Summing proves $`W_0\le\rho\sum_y F(y)`$, contradicting (11).

## Replaying the arithmetic

Run the following from this directory with Python 3 and uv. The verifier uses only integers and rational numbers. All 18 parameter cases are checked at $`e=1/200\,000`$, with $`\rho\le e`$ throughout the proof. The upper bounds on the one-point expression are evaluated at the stated endpoints. Convexity after multiplication by the positive affine denominator extends each strict inequality to its interval.

```sh
uv run --offline --no-project python verify.py --verbose
uv run --offline --no-project python audit.py
```

The sum covering the rank tests is $1.0080291$. The largest partition error is at most $0.067651$. The one-point endpoint ratios are at most $0.999005$ and the two-point ratios at most $0.993897$. These decimal bounds are rounded up.

The second program reads only the case table. It bounds the positive-excess test on 293 rational intervals and the two versions of the one-point test on 294 and 26 intervals, respectively. It checks the two-point inequality by clearing denominators. Both calculations were prepared as part of this project.

## Background and attribution

- P. Erdős and A. Gyárfás, [Split and balanced colorings of complete graphs](https://www.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf), *Discrete Mathematics* 200 (1999), 79–86. The question is [Erdős problem 617](https://www.erdosproblems.com/617).
- A. Abiad, H. Kumar and S. Pragada, [Localization of the Caro–Wei bound and its applications to bipartiteness](https://arxiv.org/abs/2609.00210), for the weighted independent-set method behind the line argument.
- [The pivot argument by @jacklarmer](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md) and [the cutoff argument by Cinna Davis and GPT-6.3 Astra](https://github.com/1337isnot1337/solved-conjectures/blob/600008a40f9d618cc0627f9271f0be5ce72ed2e6/research/bounty-continuation-2026-11-21/erdos617/cutoff.md) develop the approach of changing a small number of pivots and charging for conflicts.
- Robert Sneiderman, [A cutoff of 2.98 million for Erdős 617](https://github.com/Robby955/erdos-617-fixed-cases/blob/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000/PROOF.md) and [the partition lemma](https://github.com/Robby955/erdos-617-fixed-cases/blob/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000/PARTITION.md). These are the immediate predecessors for the structure of the proof and the deterministic extraction step. The [dependency script](lean/prepare.py) selects parts of Sneiderman’s published Lean source at this revision and adapts the numerical hypotheses. The old cutoff theorem is never imported. The [proof map](lean/README.md) identifies the new steps.

## AI disclosure

I used DeepSeek V4.1 Flash 1017, gpt-6.3-astra, and SubQ Savant 1.4 for this project.
