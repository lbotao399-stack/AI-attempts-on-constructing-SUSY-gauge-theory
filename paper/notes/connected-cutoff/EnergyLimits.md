# Energy selection and the vacuum in Step 30

The [paper](../../details.tex) uses two distinct arguments. The first
selects a coupling and a subsequence of volumes with zero stress constant
in the Ward normalization. The second concerns the reconstructed Hilbert
space. The existence of the charge operators is a separate input there.

## Sign from the slab identity

[EnergySlab.lean](EnergySlab.lean) takes the short-distance exponent
$-3-1/4$ and puts $R=x^5$, $x\ge1$, $\delta=x^{-4}$.
Write $h$ for the far contribution at this radius. The two assumptions
on $0<s\le1$ are
$$
h(s)\le C R^{-2}s^{-13/4},\qquad
|h(s)-h(0)|\le C R^2s^2.
$$
At $s=\delta$ they give $h(\delta)\le Cx^3$ and a variation at most
$Cx^2$. Thus $h(s)\le Cx^3+2Cx^2$ below $\delta$, so the integral
on the short interval is at most $3C/x$. The remainder satisfies
$$
\int_\delta^1 h(s)\,ds
\le \frac{4C}{9x^{10}}(x^9-1)\le C/x.
$$

[EnergySign.lean](EnergySign.lean) uses the nonnegative transfer reading,
the nonpositive integrated derivative from time 1 to $t$, and the slab
identity with absolute remainder bounded by $C/R^2$. It gives
$0\le 2ae+8C/x+C/x^{10}$ and hence $e\ge0$ for $a>0$.
[EnergyCompact.lean](EnergyCompact.lean) shows that if every sequence
of bounded-deficit readings on the good sets has a subsequential limit
with these properties, the negative part tends uniformly to zero there.
The good sets can depend on the period and the auxiliary label and
need only have full measure.

## From trace ratios to almost-everywhere selection

[EnergyRatio.lean](EnergyRatio.lean) works with a continuous nonnegative
ratio $r$ and $u=-V^{-1}\log r$ on a closed coupling interval. A positive
value at one point suffices when $u'=4\kappa e$ holds on the positive
set off a closed countable exceptional set and the right side is
integrable. The proof first removes possible zeros. The product of the
ratio with the exponential of the corresponding primitive is constant.
It follows that $u$ is absolutely continuous.

[EnergyRatioPeriod.lean](EnergyRatioPeriod.lean) propagates positivity
between volumes. [EnergyRatioLimit.lean](EnergyRatioLimit.lean) uses
$V_i/V_{i+k}=q<1$ and just one moving-coupling match per step at the
right endpoint $b$ of the working interval. Uniform lower bounds at
that endpoint in the first $k$ boxes start the recursion. For hierarchy
label $l$, let $U_i=\sup_l u_i^{[l]}(b)$ and
$E_i=\sup_l\int_I (e_i^{[l]})^-$ on the enclosing interval $I$.
If $0<c\le\kappa_i\le K$, the two comparisons are
$$
U_{i+k}\le q(U_i+4K E_i),\qquad
4c\int_{I'}|e_i^{[l]}|\le U_i+8K E_i
$$
for the working interval $I'\subset I$ with the same right endpoint.

[EnergyNegative.lean](EnergyNegative.lean) uses
$e^-\le\varepsilon$ where $dD\le2b'$ and bounds the tail by
$\exp(-b')(e^2+\exp(dD))$. A uniform bound on the integrals of these
two moments and bounded-deficit sign control give $E_i\to0$.
[EnergyPeriods.lean](EnergyPeriods.lean) and
[EnergyHierarchy.lean](EnergyHierarchy.lean) prove decay for any
positive integer stride, including the needed supremum bounds.
[EnergyL1.lean](EnergyL1.lean) gives convergence in $L^1(I')$
even for a varying hierarchy label.

[EnergySelection.lean](EnergySelection.lean) selects a common period
subsequence with almost-everywhere vanishing energy. Fatou's lemma
then gives a further subsequence of bounded-above deficits at almost
every coupling, allowed to depend on that coupling. For $e=-m/a$,
any further limit $m\to M$, $a\to P>0$ has $M=0$. The combined
statement is [energy_ratio_zero](EnergyRatioLimit.lean).

## Charge operators

[ChargeVacuum.lean](ChargeVacuum.lean) uses the actual domain,
adjoint relation and Weyl covariance of [Paper.Target](../../../formal/overlay/Paper/Target.lean).
Cyclicity gives a dense domain. Both operators are closable, and the
adjoint charge transforms by the conjugate representation on that
domain. Acting on the vacuum gives translation-invariant vectors,
which are multiples of the vacuum by uniqueness. The central spin
transformation changes their sign and fixes the vacuum, so these
vectors vanish. The proof assumes neither the anticommutators nor
that the charges map the common domain into itself.

## Outstanding physical inputs

The calculation does not construct the two twisted traces of the
fine-link regulator. Their continuous ratio, derivative formula,
first-box lower bound and cross-volume match must still be obtained.
The transfer and slab estimates, bounded-deficit compactness, uniform
moments, convergence of the normalized local coefficients and the
construction and algebra of the actual charges also require proofs.
The conditional Hilbert-space result cannot be used to assume the
vanishing energy needed in constructing the charges. No mass gap is used.
