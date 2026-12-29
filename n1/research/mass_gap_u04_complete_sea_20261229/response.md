# Positive mass polynomial, bounds and derivative

[Results](README.md) · [Insertion](insertion.md) · [Norm](norm.md) · [Events](events.md)

Throughout, $U$ is on the nonzero gauge-density set.
At fixed links the signs and order are those of [Insertion](insertion.md).
For a list $A$, let $b_A=\prod_{x\in A} L_x 1$ and
$P(A)=W(b_A)$. The [massless paired theorem](../mass_gap_u02_occupied_20261228/PositivePairs.lean)
says that this number is real and nonnegative on **every** rank.

## 1. Three lists

Use $p$ for optional microscopic occurrences with strength $m$,
$l$ for optional output lines with unit strength, and $A$ for
compulsory complete pairs. Define
$$
 P_{m,p,l}(A)=
 \sum_{S\subseteq p}m^{|S|}
 \sum_{D'\subseteq l}P(S+D'+A).
$$
Here $+$ means concatenation. The subsets select occurrences.
For a repeated identical line an assignment requiring it twice
has zero value. Coincidences between the lists require no
exception. The notation $P_m(A)$ in [Results](README.md) and
[Norm](norm.md) fixes $p=p_*$ and keeps $l$ implicit.

[`moment`](CompleteExpansion.lean) is the special case with
$l=[]$. [`complete`](RetainedPositive.lean) is the displayed
three-list reading. Its two recursions are
$$
 \begin{aligned}
 P_{m,x+p,l}(A)&=P_{m,p,l}(A)+m P_{m,p,l}(x+A),\\
 P_{m,p,x+l}(A)&=P_{m,p,l}(A)+P_{m,p,l}(x+A).
 \end{aligned}
$$
In Lean, `complete_cast` identifies the real number, cast to
$\mathbb C$, with $W(T_1(l)T_m(p)b_A)$. This identity is
valid for all real $m$. For $m\ge0$ it is a positive sum.
In particular the compulsory reading is bounded by the reading
including the optional outputs. When $p=p_*$ the operations
commute, so
$$
                 P_m(A)=W_m(T_1(l)b_A).
$$
This last identity allows linear integration even when the
output norm has no such equality.

## 2. The physical interval

With the complete microscopic frame,
[`physical_moment` and `vacuum_polynomial`](CompletePhysical.lean)
give, for $0\le m\le1$,
$$
 \begin{aligned}
 p_m&=P_{m,p_*,[] }(\varnothing),\\
 V_m(b_A)&=(1-m)^{|A|}P_{m,p_*,[] }(A).
 \end{aligned}
$$
For $0\le t\le m$ the nonnegative coefficients and degree at
most $|p|$ imply
$$
 P_{t,p,l}(A)\le P_{m,p,l}(A),\qquad
 t^{|p|}P_{m,p,l}(A)\le m^{|p|}P_{t,p,l}(A).
$$
[Bounds](CompleteBounds.lean) proves this directly by the
first recursion. Since $p_1=1$,
$m^{|p_*|}\le p_m\le1$ on the physical interval. We make
no uniform lower bound from this power. The number of
microscopic pairs grows with volume in lattice units.

## 3. Response without a divided inverse

The [derivative at zero increment](CompleteResponse.lean)
of $F(T_h(p)a)$, for a fixed linear functional $F$, has
one contribution $F(L_x a)$ for every position. The Lean
statement uses the real part and $h=t-m$. The group law
$T_m T_{t-m}=T_t$ then gives the derivative at any $m$.
Use $F=W\circ T_1(l)$ with the commuting mass insertion.
[Susceptibility](CompleteSusceptibility.lean) yields
$$
  \frac{d}{dm}P_{m,p,l}(A)
   =\sum_{x\in p}P_{m,p,l}(x+A).
$$
The sum is over the full list. At the new compulsory
occurrence, $L_x^2=0$ removes the duplicated choice from
the product. Each term is nonnegative for $m\ge0$.

At the endpoints the derivative of the true vacuum is taken
within $[0,1]$. With the physical rescaling this gives
$$
 (1-m)\frac{d}{dm}\operatorname{Re}p_m
       =\sum_{x\in p_*}\operatorname{Re} V_m(b_{[x]}).
$$
No power of $m^{-1}$ or $p_0^{-1}$ enters the proof. This
is a pointwise response. Differentiation after taking the
physical cutoff limit would require further estimates.

## 4. Gauge normalization

Let $dU$ be the [original link Haar measure](../mass_gap_u01_finite_input_20261228/ActualSU2HaarU01.lean)
and $g_\beta$ the gauge weight with its full smooth collar.
[Continuity](CompleteContinuity.lean) first proves continuity
of $g_\beta(U)V_m(a)$ for a fixed exterior bra $a$.
The induction starts with finite ordered words and extends
them by right multiplication. This also proves continuity
for $g_\beta W_m(a)$ by applying the massless result to
$T_m(p_*)a$. It needs no pointwise extension of an inverse
across the boundary of support.

[Partition](CompletePartition.lean) identifies the real
normalizer with the original complex denominator, by
casting the integral of $g_\beta\operatorname{Re}p_m$.
It is nondecreasing in $m$ on $[0,1]$. Hence
$$
 0<\mathcal Z_0\le\mathcal Z_m
$$
by [the existing massless positivity proof](../mass_gap_u02_finite_measure_20261228/PartitionPositive.lean).
In particular the unperturbed regulator still normalizes the
empty reading at zero mass. This comparison leaves the actual
mass-dependent denominator in every observable.
