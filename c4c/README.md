# How far the three-cut Behrend tower can go

**André Röhrig · 7 December 2026**

I bounded the growth of the tower with Alexander LaVerdi’s three fixed affine cuts from both sides. Its asymptotic Behrend exponent lies between **2.5856451875 and 2.5857089194**. In particular the construction gives $C_{4c}\le 2.5857089194$. The catalogue currently gives $2.5857265253$ for these cuts. The lower endpoint applies only to the exponent obtainable from the volumes of this particular tower. [Catalogue](https://github.com/teorth/optimizationproblems/blob/82efea5/constants/4c.md) · [LaVerdi’s geometry and potential proof](https://github.com/alexanderlvdi/baku-verified-results/tree/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857) · [Elsholtz–Roth](https://arxiv.org/abs/2611.40206)

## A two-sided comparison

Let $T_d$ be the main block, $b_d(w)$ its slice volume, and $f_d$ the volume of the free set at level $d$. For an affine cut $(c,s)$ put $U(w)=c+s(w+1/4)$, $V(w)=c+s(w-1/4)$ and $\phi(w)=\max(0,U(w)-1/4)$. Write $A_i$ for the slice transfer at cut $i$. For an input profile $b$ and a scalar $f$, this gives

$$
A_i(b,f)(w)=
\begin{cases}
2\int_{\phi(w)}^{U(w)} P(t)\,dt & 0\le w<1/4,\\
\int_{\max(0,V(w))}^{3/4} b(t)\,dt & 1/4\le w<3/4,
\end{cases}
$$

where $P=b$ below $1/4$ and $P=f$ above it. The three cuts in order are $(-2383/10000,181/125)$, $(-413/2000,343/250)$ and $(-1249/10000,5827/5000)$. Let $N(b)$ be the added notch volume at the final cut. All these operators preserve order and are homogeneous in their inputs. The high and low slices and the added notch are disjoint up to sets of measure zero.

For a trial rate $\lambda$, a positive bounded step profile $b$ with positive minimum, and $f\gt 0$, put $h=A_1(b,f)$. To get an upper volume bound it suffices to prove

$$
A_0(b,f)\le\lambda b,\qquad
\int A_2(h,\lambda f)+N(h)\le\lambda^3 f.
$$

Indeed, choose $M$ large enough to bound the finitely many starting profiles and free volumes by $M\lambda^d b$ and $M\lambda^{d+1}f$ respectively. The main transfer uses $(b_d,f_{d-1})$. The two side transfers for $f_d$ use $(b_{d-2},f_{d-3})$ and then $f_{d-2}$. Substituting the bounds at those indices gives the same comparisons at the next dimension. This proves $\operatorname{vol}(T_d)\le M\lambda^d\int b$ for all later $d$. Reversing the inequalities and using a sufficiently small positive starting multiplier gives the lower comparison. Positivity of the finitely many starting slice profiles and free volumes is the base case in the published tower construction. [Tower induction and the starting blocks, §§1 and 6](https://github.com/alexanderlvdi/baku-verified-results/blob/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857/PROOF_COMPLETE.md)

The checker constructs separate profiles for the lower rate $560297/10^6$ and upper rate $560313/10^6$. Thus both the liminf and limsup of $\operatorname{vol}(T_d)^{1/d}$ lie in this interval. The usual volume-to-progression-free-set exponent is $2\sqrt{2\log_2(1/\lambda)}$, decreasing in $\lambda$. The smaller rate gives the claimed upper bound for $C_{4c}$. The larger rate bounds the asymptotic improvement available from the fixed tower through this volume formula.

## Verifying the integrals

I partition $[0,3/4)$ into 192,000 equal cells. On each cell $[l,r)$ the low-zone integral contains the interval from $\phi(r)$ to $U(l)$ when it is nonempty, and is contained in the interval from $\phi(l)$ to $U(r)$. The high-zone lower endpoints are similarly bracketed by their endpoint values. Prefix sums integrate the input step functions exactly.

For the final cut let $\beta=c+s/4$ and $a=\max(0,\beta+s/8-1/4)$. At height $\omega\in[0,1/8)$ the notch accepts input levels from $\phi(\omega)$ to the smaller of $1/4$ and

$$
g(\omega)=\frac{(1-8\omega)(\beta-s\omega)+16\omega a}{1+8\omega}.
$$

Here $\beta\ge s/8$, so the first product is nonnegative and decreasing throughout. On each of 16,384 equal height intervals, substituting the appropriate endpoints into its three factors gives a lower and upper rectangle. Rounding their horizontal endpoints inward for the lower comparison and outward for the upper comparison preserves the bound. The checker then verifies every main-cell inequality, both side-volume inequalities and the logarithmic conversion using rational arithmetic. The trial-profile iterations only supply witnesses. The final tests determine whether each witness works. [Checker](verify_tower.py)

## Replay

~~~sh
uv run --no-project python -B verify_tower.py
~~~

The checker uses the Python standard library and builds both profiles from constant starting arrays.

I used DeepSeek V4.1 Flash 1017 to prepare some of my prompts, and gpt-6.2-astra assisted with the proof and verification code.
