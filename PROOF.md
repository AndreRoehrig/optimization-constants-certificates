# A 219-position construction for the Heilbronn triangle problem

**[André Röhrig](https://github.com/AndreRoehrig) · 13 December 2026**

Write $\Delta(n)$ for the largest possible minimum triangle area among $n$ points of the closed unit square. An exponent $\eta$ is admissible if some $c>0$ and some $n_0$ work for **every** $n\ge n_0$ in the inequality $\Delta(n)\ge c n^{-2+\eta}$. Let $S$ be the supremum of the admissible real exponents.

**Theorem.** Every rational $0\le\eta<1/6548$ is admissible. In particular,

$$
\Delta(n)\ge c n^{-2+1/6549}\quad(n\ge n_0),
\qquad S\ge\frac{1}{6548}.
$$

The constants may depend on $\eta$. The proof gives no uniform positive constant at the endpoint.

**What changes.** The cost of the construction depends on how far out in a polynomial determinant we put a nonzero coefficient. [Max Petersen](https://github.com/mvp593) [alternates just one monomial](https://github.com/mvp593/math/tree/08f8194adef63b14960e46499d0add01613c1916) in the last Frobenius factor, reaching degree 539. I move the shortest list to the first row in both lower factors and translate the three ordinary rows by $0,38,1$ places. The second row also has a separate term of degree zero. Whenever this term is used, the other rows can reach at most $72+145=217$. The desired coefficient sits at the very next degree, 218. The rank test at degree zero still works with a zero third entry. This is the reason the two changes work together.

Sections 1 and 2 give the new construction. Sections 3 and 4 detail its use in the composite modulus and sampling arguments of [Giraudin](https://hexagonmath.org/pdf/2611.00095v1), with [4latte's ray count](https://github.com/bigospeedrun/verifier/issues/350) and Petersen's formalization. The lattice counting estimates used below are proved in the linked Lean modules. Section 5 calculates the new exponent and passes to arbitrary sizes.

## 1. Three rows over a cubic field

Let $r\ge5$ be prime. Work over $F=\mathbb F_r$ and $K=\mathbb F_{r^3}$. Fix a power basis $1,\theta,\theta^2$ and denote its coordinate maps by $c_0,c_1,c_2$. Write $N$ and $\operatorname{Tr}$ for norm and trace to $F$, and put $V(x,y,z)=(y-x)(z-x)(z-y)$.

A label $x\in K$ determines a polynomial column $R(x)$ over $F$. In each row, choose two options independently from the middle column of this table, allowing repetitions. Each option lists an exponent, a position and a signed weight. The last column gives one fixed triple in the same order.

| Row | Options for either low digit | Top triple |
| --- | --- | --- |
| 1 | $(0,1,-1),(1,2,-1),(2,0,1)$ | $(2,0,1)$ |
| 2 | $(0,1,1),(0,3,1),(1,4,-1),(2,0,1)$ | $(1,38,6)$ |
| 3 | $(0,3,-1),(0,1,1),(1,4,1),(2,0,1)$ | $(0,1,-1)$ |

For choices $(a,b,c),(d,e,f)$ and top triple $(j,u,w)$ define

$$
Z=x^{a+rd+r^2 j},\qquad \ell=5b+30e+u .
$$

Sum over all choices to obtain the ordinary part of the row. In rows 1 and 2 the summand is $cfw\sum_{i=0}^2 c_i(Z)t^{\ell+i}$. In row 3 it is $cfw\sum_{s=0}^4\operatorname{Tr}(\theta^s Z)t^{\ell+4-s}$. Finally add the control term $c_0(x)N(x)^2$ to row 2 only.

The ordinary degrees are bounded by $2(5+30)+2=72$, $4(5+30)+38+2=180$ and $4(5+30)+1+4=145$. Only the two position-zero options in row 1 with coordinate zero can give an ordinary constant. Their field value is $x^{2(1+r+r^2)}=N(x)^2$. Hence

$$
R(x)(0)=N(x)^2(1,c_0(x),0)^{\mathsf T}.
$$

For nonzero labels the first entry is nonzero. If all the two-by-two minors at zero vanish, the ratios of the second to first entries force all three $c_0$ values to agree.

[Digit lists](Submission/DigitDesign.lean) · [Constant column and rank implication](Submission/GiraudinControlColumn.lean)

## 2. The determinant coefficient

![The highest degree with the row 2 control is 217. At degree 218 the 576 ordinary products are the only candidates.](figures/degree-218.svg)

*Figure 1.* Each tick marks a possible degree. Counts are for the product of the three rows in one column order, before signs and cancellations. The table separates the ordinary part of row 2 from its control term at degree zero.

**Lemma.** For arbitrary $x,y,z\in K$,

$$
[t^{218}]\det(R(x),R(y),R(z))=18N(V(x,y,z)).
$$

**Proof.** The control term cannot contribute by the degree bound $72+145<218$. For an ordinary term write $A,D$ for the sums of the three low positions in the first and second digits respectively. Both are between 0 and 10. Write $\mu,\nu$ for the coordinate indices in rows 1 and 2, and $s$ for the trace index in row 3. Since $218=39+4+5\cdot5+30\cdot5$, the degree condition is

$$
\mu+\nu-s+5(A-5)+30(D-5)=0 .
$$

Reduction modulo 5 and $\lvert\mu+\nu-s\rvert\le4$ give $\mu+\nu=s$. After division by 5 the bound $\lvert A-5\rvert\le5$ forces $A=5$ modulo 6 and hence exactly. Then $D=5$. The converse holds by substitution.

For field values $U,W,Z$ in the three rows, summing the surviving coordinate choices gives

$$
\sum_{\mu,\nu=0}^2 c_\mu(U)c_\nu(W)\operatorname{Tr}(\theta^{\mu+\nu}Z)
=\operatorname{Tr}(UWZ).
$$

For each low digit the signed coefficient at position 5 is $V(x,y,z)$. One can see this by multiplying the three option polynomials in a fresh variable $v$,

$$
\operatorname{coeff}_{v^5}\Bigl((x^2-v-xv^2)(y^2+v+v^3-yv^4)(z^2+v-v^3+zv^4)\Bigr)
=yz^2-y^2z-xz^2+xy^2+x^2z-x^2y .
$$

Consequently the unpermuted product contributes

$$
\operatorname{Tr}\big(V(x,y,z)V(x^r,y^r,z^r)(-6x^{2r^2}y^{r^2})\big).
$$

The first two factors together are symmetric. The signed sum of $-6X^2Y$ over permutations of $X,Y,Z$ equals $6V(X,Y,Z)$. Applying this with $X=x^{r^2}$ and likewise for $Y,Z$ gives six times the product of the three conjugate Vandermondes inside the trace. This product is $N(V)$, and the trace of a base-field element multiplies it by three. This proves the lemma. As $r$ divides neither 2 nor 3, the coefficient is nonzero whenever the labels are distinct.

[Trace and norm identities](Submission/EncodingIdentity.lean) · [`source_position_det_coeff_eq_18_norm`](Submission/GiraudinRows.lean)

## 3. Integer digits and the cost of repeated labels

Set $H=218$ and $k=H+1=219$. Put $M=4800k^2r^3$, take a prime $b$ with $600k^2r^2 M<b\le1200k^2r^2 M$, and define

$$
B=rb,\quad h=rB^H=r^k b^H,\quad \tau=\lfloor B^H/2\rfloor.
$$

Bertrand's postulate supplies $b$. We have $B\asymp r^6$, $rM<b$ and $br/M^2\le1/4$. Constants in comparisons are independent of $r$.

Choose a uniform label in $K^\times$. For each coefficient of $R(x)$ in positions $0,\ldots,H$ take its representative in $[1,r]$, including $r$ for zero. In row 3 add $rm$ with an independent uniform integer $0\le m<M$ for each position. Evaluate the resulting integer column at $B$ and reduce modulo $h$. Take three independent columns to form $C$. Its top left entry is a unit at both primes by the degree-zero formula and $b>r$.

Let $J$ mean that $\det C$ has a representative in $[-\tau,\tau]$. Before evaluation write the determinant as $\sum_j a_j t^j$. For each of six permutations, two positions fix the third, giving $\lvert a_j\rvert\le A_0=6k^2r^3M$. Since $B-1\ge100A_0$, the contribution below degree $H$ has magnitude less than $B^H/100$. The remaining contribution divided by $B^H$ reduces to $a_H$ modulo $r$. If the labels are distinct, Section 2 makes this a nonzero residue. Adding multiples of $h$ cannot make the quotient zero. Thus $J$ requires a repeated label.

For $p=r,b$ let $d_p$ be the largest depth up to $k,H$ respectively at which every two-by-two minor vanishes modulo $p^{d_p}$. Put

$$
D=r^{d_r} b^{d_b},\qquad
D^+=\left(\sum_{i=0}^{d_r}r^i\right)\left(\sum_{j=0}^{d_b}b^j\right).
$$

We need the stronger estimate $\mathbb E[D^+\mathbf 1_J]\le33/r^3$. Here are the details because the zero third entry changes the rank calculation.

Fix the labels and the first column. At either prime, vanishing minors determine the bottom entries in columns 2 and 3 modulo the required power, since the top left pivot is a unit. At $b$, depth $j$ successively fixes their first $j$ digits. Each digit is less than $b$, and $B^u/b^u=r^u$ is invertible modulo $b$. The probability is at most $M^{-2j}$. At $r$, depth one requires a common value of $c_0$. Beyond the digits already fixed, lifting the congruence from depth $t$ to $t+1$ for $t\ge j+1$ determines the fresh variable $m_{t-1}$ modulo $r$ in each bottom entry, with coefficient $b^{t-1}$. All ordinary residues are fixed, and $r$ divides $M$. Thus the joint probability of depths at least $i,j$ is at most

$$
M^{-2j} r^{-2\max(i-1-j,0)}
$$

and vanishes for $i>0$ unless the three coordinates agree. Multiplying by $r^i b^j$ and summing, the $i=0$ terms cost at most 2. For $i>0$ the inner sum over $i$ is at most $3r^{j+1}$ before the factor $(b/M^2)^j$, giving at most $6r$ in total. For each of the three choices of an equal pair, the pair has probability $1/(r^3-1)$, and the third label has the specified coordinate with conditional probability at most $r^2/(r^3-1)$. The union bound gives

$$
\mathbb E[D^+\mathbf 1_J]
\le\frac{3}{r^3-1}\left(2+\frac{6r^3}{r^3-1}\right)
\le\frac{33}{r^3}.
$$

[Integer digits](Submission/GiraudinLift.lean) · [Joint depths](Submission/GiraudinValuation.lean) · [Short determinant and divisor moment](Submission/GiraudinMomentApplication.lean)

## 4. From integer columns to the square

Choose a prime $h^6<q\le2h^6$, put $L=r^3$ and set $X=Lhq$. Use the same two random choices for the entire sample.

* Choose $G$ uniformly in $\mathrm{SL}_3(\mathbb Z/h\mathbb Z)$.
* Choose the random cap $U$ of [the slab construction](Submission/GiraudinSlabLaw.lean) over $\mathbb F_q$ with relation parameter $2h$. Its size $s$ satisfies $s\ge q^2/(8000h^2)$. It uses the graph of $x^2-\lambda y^2$ for a nonsquare $\lambda$, with $0\le x<\lfloor q/(4000h^2)\rfloor$, a restricted translation and an invertible linear map. The size hypothesis $q\ge8000h^2$ holds for our parameters.

Conditionally on these choices generate independent columns. For a fresh source column $a$ of Section 3, choose the residue $Ga$ modulo $h$, a uniform element of $U$ modulo $q$, and a uniform joint lift $(u,v,w)$ in the integer box $[0,X)^2\times[X,2X)$. The Chinese remainder theorem gives $L^3$ lifts for each pair of residues. Project to $(u/w,v/w)$. For a matrix $A$ of three lifted columns the area is

$$
\frac{\lvert\det A\rvert}{2w_1w_2w_3}.
$$

Thus an area smaller than $\tau/(16X^3)$ implies $\lvert\det A\rvert\le\tau$.

![The rays through A and A′ coincide. Dividing by height gives three points forming a triangle of area 3/20.](figures/projection.svg)

*Figure 2.* For $X=10$, take $A=(2,2,10)$, $A'=(3,3,15)$, $B=(9,3,12)$ and $C=(3,9,12)$. The rays through $A$ and $A'$ agree. The determinant for $A,B,C$ is 432, giving area $3/20$. These columns illustrate the box and projection only.

**Coincident pairs.** On a fixed ray, residues modulo $q$ lie on the line generated by its primitive integer direction. A cap contains at most two points of this line. Fix also the residue modulo $h$. Each allowed residue pair leaves at most $L$ choices of $w$ and each such height determines at most one point of the ray. Each eligible lift has conditional mass $1/(sL^3)$ given its source and the shared choices. The same ray bound survives averaging over the source. Using even $2(L+1)$ in place of $2L$ gives

$$
\Pr(\text{equal projections})\le\frac{32000h^2}{q^2L^2}.
$$

See [the ray argument](Submission/GiraudinRayPartners.lean) and [`sampleColumn_pair_collision_bound_ray`](Submission/GiraudinSampleLaw.lean).

**Triples with distinct projections.** Condition only on the three source columns $C$. For clarity, the two counting results we use from the composite construction are stated here with their normalizations. Their proofs, including the singular determinant case, are in this repository.

1. Let $E$ be the product of the last elementary divisors in the two local Smith forms, with valuations truncated at $k$ and $H$. The first pivot is a unit and the middle divisors have product $D$. The lattice of integer vectors reducing into the row span has index $DE$. The [Smith form and orbit estimate](Submission/GiraudinCompositeSmith.lean) gives $\lvert\mathcal O_C\rvert\ge (21/64)^2 h^8/(D^3 E^2)$ for the orbit of $C$ under $G$. The orbit is uniform.
2. Write $W(A)=(q^3/s)^3\Pr(\text{all columns of }A\bmod q\text{ belong to }U)$. At a fixed determinant $t$ with $\lvert t\rvert<q$, the [weighted lattice count](Submission/GiraudinFiveOne.lean), applied to [boxed triples](Submission/GiraudinTripleCount.lean), bounds the sum of $W(A)$ by
   $C_0\log^2(2X)X^6/(DE)^2$.
   Here $C_0$ is the absolute constant `slabCountConstant`. The rows must belong to the above lattice, the entries have absolute value at most $2X$, the heights are nonzero and the projections pairwise distinct. All these hypotheses hold for the triples under consideration. The proof splits into the [nonzero determinant](Submission/GiraudinFixedDet.lean) and [zero determinant](Submission/GiraudinZeroCount.lean) counts.

Every eligible lift has rows in that lattice. Since $2\tau<h$ and $\tau<q$, at most one determinant in the interval is possible, and it requires $J$. Averaging the cap and the common $G$ gives each eligible matrix probability $W(A)/(\lvert\mathcal O_C\rvert q^9 L^9)$. Combining the two estimates cancels $E$ and leaves $D$. Using $q^9 L^9=(X/h)^9$ and $D\le D^+$, the conditional bound is

$$
\frac{C_0}{(21/64)^2}\log^2(2X)\frac{h}{X^3}D^+\mathbf 1_J .
$$

Averaging by Section 3 bounds the probability of a small triangle on three distinct projections by $C_1\log^2(2X)h/(X^3r^3)$ with $C_1=33C_0/(21/64)^2$. See [`conditional_sample_triple`](Submission/GiraudinTripleCount.lean) and [the full sampling law](Submission/GiraudinSampleLaw.lean).

## 5. Deletion and all sufficiently large sizes

Fix $0\le\gamma<1$ and draw $2m$ columns, where

$$
m=\left\lfloor r^\gamma\sqrt{X^3/\tau}\right\rfloor .
$$

Count equal pairs and small triples with distinct projections. Linearity of expectation bounds their expected total divided by $m$ by

$$
\frac{\binom{2m}{2}}m\frac{32000h^2}{q^2L^2}
+\frac{\binom{2m}{3}}m C_1\log^2(2X)\frac{h}{X^3r^3}.
$$

The following table gives the power of $r$ up to positive constant factors.

| Quantity | Power |
| --- | ---: |
| $B$ | $6$ |
| $h=rB^{218}$ | $1309$ |
| $\tau$ | $1308$ |
| $q$ | $7854$ |
| $X=r^3 hq$ | $9166$ |
| $\sqrt{X^3/\tau}$ | $(3\cdot9166-1308)/2=13095$ |

The two normalized terms are respectively $O(r^{\gamma-1})$ and $O((\log r)^2r^{2\gamma-2})$. Both tend to zero. For every sufficiently large prime there is therefore a sample with fewer than $m$ bad pairs and triples in total. Remove one index from each and retain any $m$ surviving indices. The projections are distinct. Each triangle has area at least $\tau/(16X^3)\ge r^{2\gamma}/(64m^2)$, since the floor retains at least half of the positive real sample size once it exceeds two.

![The only two triangles below 1/40 share P. Deleting P leaves five points with minimum triangle area 1/20.](figures/deletion.svg)

*Figure 3.* A finite example of the deletion step. Divide $(3,2),(13,6),(18,12),(11,16),(4,14),(8,9)$ by 20 to obtain $A,B,C,D,E,P$ in order. At the illustrative cutoff $1/40$, exactly $BEP$ and $ADP$ are too small, with areas $13/800$ and $14/800$. Both disappear when $P$ is deleted. The [figure generator](draw_figures.py) checks every triple.

Write $\alpha=13095+\gamma$. There are constants $a,A>0$ such that $ar^\alpha\le m\le Ar^\alpha$ uniformly in both auxiliary primes. Given any sufficiently large $n$, apply Bertrand's postulate above $\lceil(n/a)^{1/\alpha}\rceil$. The resulting prime $r$ gives $n\le m\le Cn$ for a fixed $C$. Restricting to $n$ points preserves the area bound, so

$$
\Delta(n)\gg_\gamma n^{-2+2\gamma/(13095+\gamma)} .
$$

For $0\le\eta<1/6548$ take $\gamma=13095\eta/(2-\eta)$. It lies in $[0,1)$ and yields the required saving. The particular choice $\gamma=13095/13097$ gives $1/6549$. The set of admissible real savings is bounded above, since triangle areas in the square are at most one and any $\eta>2$ would force them to grow without bound. Density of the rationals now gives $S\ge1/6548$. This last step needs no estimate at $\gamma=1$.

[Budget](Submission/GiraudinScales.lean) · [Finite configuration](Submission/GiraudinConfiguration.lean) · [Cardinality](Submission/GiraudinCardinality.lean) · [Interpolation](Submission/Interpolation.lean) · [Rational family](Submission/GiraudinFamily.lean) · [Real supremum](Submission/SavingExponent.lean) · [Final statements](Submission.lean)

## Sources and scope

The starting point is [A power improvement in the Heilbronn triangle lower bound](https://github.com/openai/math/tree/main/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026). Giraudin's [Sections 2–6](https://hexagonmath.org/pdf/2611.00095v1) give the composite-modulus framework and discuss the intervening improvements by Ivan Blinov and the Euler team. The Lean source extends [Max Petersen's 540-position version](https://github.com/mvp593/math/tree/08f8194adef63b14960e46499d0add01613c1916), including [4latte's counting improvement](https://github.com/bigospeedrun/verifier/issues/350). The [notice](NOTICE) details software reuse. The formal argument is self-contained relative to the pinned Lean and Mathlib dependencies. The separate [exact checker](verify.py) covers the new finite identity and the scale arithmetic.

## AI disclosure

I used DeepSeek V4.1 Flash 1017 in earlier project work and gpt-6.3-astra for assistance with this search, proof and verification code. I also used SubQ Savant 1.4 for this project.
