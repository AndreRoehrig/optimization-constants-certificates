# A partition estimate with penalties on pairs

This is the deterministic argument in [Robert Sneiderman's partition lemma](https://github.com/Robby955/erdos-617-fixed-cases/blob/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000/PARTITION.md), with parameters chosen for [the present proof](README.md). Its antecedent is the [penalized partition argument by Cinna Davis and collaborators](https://github.com/1337isnot1337/solved-conjectures/blob/600008a40f9d618cc0627f9271f0be5ce72ed2e6/research/bounty-continuation-2026-11-21/erdos617/penalized-partition.md).

Let the vertex mass be $`0<\rho\le1/200\,000`$. Give each unordered pair in a finite graph a nonnegative penalty $`\omega_{xy}=\omega_{yx}`$, with $`\omega_{xx}=0`$. For $U$ let $`\Omega(U)`$ be $`\rho^2`$ times the sum of penalties on its unordered pairs. Write $`u(U)=\rho|U|`$, $W(U)$ for the mass of internal nonedges and $`\Phi(U)=2u(U)-u(U)^2+2W(U)`$.

**Lemma.** Suppose every independent $`I\subseteq Y`$ satisfies

```math
|I|-\sum_{\{x,y\}\subseteq I}\omega_{xy}\le k.
```

Then $`\Phi(Y)-4\Omega(Y)\le k`$. Suppose also that $k$ is a positive integer, $`u(Y)\le k+0.043`$ and

```math
\Phi(Y)-2L\Omega(Y)\ge k-\delta,\qquad L=6.1,\quad 0\le\delta\le0.068.
```

Then $Y$ admits a partition into $k$ nonempty parts with

```math
\sum_S \big((1-u(S))^2+2W(S)\big)\le\delta .
```

## Deletion and neighborhood steps

Keep a residual set $U$, nonnegative vertex costs $`h_x`$ and a real cap $K$. For every independent set in $U$ require

```math
|I|-\sum_{\{x,y\}\subseteq I}\omega_{xy}-\sum_{x\in I}h_x\le K .
```

Initially the costs vanish and $K=k$. Set $`D_x=u(N[x]\cap U)`$, $`w_x=\rho\sum_{y\in U}\omega_{xy}`$ and

```math
P_{a,b}=\Phi(U)-2a\Omega(U)-b\rho\sum_{x\in U} h_x .
```

Removing only $v$ preserves the cap and changes the potential by

```math
P_{a,b}^{\rm new}-P_{a,b}=\rho(2D_v-2-\rho+2aw_v+bh_v).
```

For the other step take $v$ minimizing $`2D_x+aw_x+bh_x`$, set $`S=N[v]\cap U`$, $s=u(S)$ and $`U'=U\setminus S`$. Increase $`h_y`$ on $U'$ by $`\omega_{vy}`$. Adjoining $v$ to an independent set in $U'$ gives the new cap $`K'=K-1+h_v`$. Put $`w'_v=\rho\sum_{y\in U'}\omega_{vy}`$ and $B(S)=(1-s)^2+2W(S)$. Then

```math
P_{a,b}-P_{a,b}^{\rm new}
\le 1-B(S)+(b-a\rho)w'_v-asw_v-bsh_v . \tag{1}
```

Indeed $`\Phi`$ decreases by $`2s+s^2-2W(S)-2\rho\sum_{x\in S}D_x`$. The decrease in $`2\Omega`$ is at least $`\rho\sum_{x\in S}w_x+\rho w'_v`$, counting all ordered incidences from $S$ and the reverse incidences to $v$. The change of the vertex costs contributes $`-b\rho\sum_{x\in S}h_x+bw'_v`$ to the left side of (1). Applying the minimum property gives (1).

## The basic cap

We show $`P_{2,2}\le K`$ for any residual instance by induction on its size. For the empty graph this follows from the empty independent set. Choose the minimizing $v$ with $a=b=2$. If removing just $v$ does not decrease $`P_{2,2}`$, induction suffices. Otherwise $`2w_v+h_v\le1-s+\rho/2`$. Using $`s\ge\rho`$ and $`w'_v\le w_v`$,

```math
(2-2\rho)w'_v-2sw_v-2sh_v+h_v
\le (1-s-\rho)(2w_v+h_v)\le (1-s)^2.
```

For the last step a negative coefficient already suffices. With nonnegative coefficient use the preceding bound on $`2w_v+h_v`$. Thus (1) bounds the loss by $`1-h_v`$ and induction with $K'$ proves the claim.

## Extracting the parts

Now take $a=L=6.1$, $b=4.5$, $t=0.93$, $`\epsilon=0.068`$ and $`s_0=0.738`$. Write $`P=P_{a,b}`$. Keep a nonnegative integer $l$ of parts still needed and accumulated cost $`c\ge0`$, starting at $l=k,c=0$, with

```math
K=l+c,\qquad l+2c-\epsilon\le P\le P_{2,2}\le l+c .
```

In particular $`c\le\epsilon`$. The slack $l+2c-P$ starts at most $`\delta`$. If the remaining set is empty then $l=0$. Otherwise choose the minimizing $v$.

If $`2w_v+h_v\ge t`$, set aside $v$ for later insertion. This leaves $l,c$ unchanged and increases $P$ by at least $`\rho(bt-2-\rho)`$ since $`a\ge b`$. When $l=0$ this case must apply, by the singleton cap $`h_v\ge 1-c>t`$.

Otherwise $`l\ge1`$. In the neighborhood step the new $P$ is at most $`P_{2,2}^{\rm new}-(b-2)w'_v`$, since the updated vertex costs include all the penalties from $v$ to $U'$. Using the basic cap on the residual graph and (1) with the invariant gives

```math
(1-s)^2\le \epsilon+(2-as)w_v+(1-bs)h_v.
```

For $`s\le2/a`$ the right side is at most $`\epsilon+t(1-as/2)`$ since $`b\ge a/2`$. This is less than $(1-s)^2$ by $`\epsilon+t<1`$ and $`ta/2\ge2`$. For $`s>2/a`$ both coefficients are nonpositive. Hence $`s\ge1-\sqrt{\epsilon}\ge s_0`$. The inequalities $`as_0\ge b`$ and $`bs_0\ge2`$ now give, from (1),

```math
P-P^{\rm new}\le1-B(S)-2h_v .
```

Record $S$ and change $(l,c)$ to $`(l-1,c+h_v)`$. This reduces the slack by at least $B(S)$ and preserves the invariant. Each step removes at least one vertex. At the end $l=0$ and the slack is $`2c\ge0`$, so the sum of the recorded costs plus $`\rho(bt-2-\rho)`$ per vertex set aside is at most $`\delta`$.

Insert each vertex set aside into a currently smallest part. Before insertion its mass is at most $`(k+0.043)/k\le1.043`$. Its cost $B(S)$ increases by at most $`\rho(4s-2+\rho)`$ even if all new pairs are missing. This is at most the available $`\rho(bt-2-\rho)`$. All $k$ parts were recorded as nonempty neighborhoods. This proves the lemma.
