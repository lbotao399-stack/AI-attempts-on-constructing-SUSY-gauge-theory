# The heat estimate and the ordered graph

[Heat.Bound.reconstruction](ChargeLimit/HeatContinuation.lean) constructs
the **unique** tempered frequency functional $F$ satisfying both the full
cut restriction and $\operatorname{continuation}(F)=H$ on the tube.
[Heat.Table.envelope](ChargeLimit/HeatEnvelope.lean) then gives the graph
bound used in [reconstruction](RECONSTRUCTION.md). All the results apply
also at orders zero and one.

## Precise hypothesis

Fix one labelled word of length $k$. Write $V(t)$ for
`Paper.shifted t 0`. Its imaginary time at slot $j$ is $-t(k-j)$,
with slots numbered from zero. The [bound](ChargeLimit/HeatControl.lean)
requires $H$ holomorphic on `Paper.tube k` and, for two fixed constants
$C\geq 0$ and $N\in\mathbb N$,

$$
 |H(z)|\leq C d^{-N}
 \qquad (0<d\leq1,\ z-V(d)\in\mathrm{tube}).
$$

The estimate is uniform in all real coordinates and even for unbounded
imaginary gaps with the stated margin. An estimate just on compact
Euclidean configurations does not imply this hypothesis. In the
ordered application, for each array of labels there must be such a kernel
whose Euclidean read on every ordered test is the given number, with
`Paper.timeFactor` for each label. The constants can depend on the array.
`Table.canonical` shows that the continuation recovered from the ordered
table itself has the same estimate.

## From the interior to a tempered boundary

Work in the Euclidean inner product on the full frequency bundle. Use the
Fourier convention of mathlib, in cycles. For a compactly supported
Schwartz function $\varphi$ put

$$
 T_z(\varphi)=\int \widehat\varphi(x)H(z+x)\,dx,\qquad
 E_w(\xi)=\exp(2\pi i\langle \xi,w\rangle).
$$

Here the pairing extends complex linearly in $w$. The
[transport identity](ChargeLimit/HeatTransport.lean)
$T_{z+w}(\varphi)=T_z(E_w\varphi)$ holds along a complex line in a real
direction joining two interior points. For a real displacement this is
a change of integration variable. Convexity, local uniform bounds and
holomorphy of both sides on the line give the complex identity. Compact
support is important because the complex multiplier can grow.

Set $t_n=2^{-n}$, take $\chi$ smooth compactly supported and one near
zero, and apply $T_{V(t_n)}$ to
$\chi(t_n\xi)E_{-V(t_n)}(\xi)\varphi(\xi)$. For compact frequencies this is
eventually constant, with value independent of the positive height used
for compensation. For general Schwartz inputs the
[difference](ChargeLimit/DyadicSlices.lean) between successive readings
uses the smaller height $t=t_{n+1}$ and a fixed multiplier evaluated at
$t\xi$. That multiplier is

$$
 (\chi(\eta)-\chi(2\eta)) E_{-V(1)}(\eta).
$$

It vanishes near zero. [Factoring out](ChargeLimit/AnnularDecay.lean)
$\|\eta\|^{2(N+1)}$ leaves a smooth compact function. Substituting $t\xi$
gives $t^{2(N+1)}$ times a continuous Schwartz family. Its Fourier
$L^1$ norms are bounded along the sequence. The heat bound with margin
$t/2$ therefore yields a [summable difference](ChargeLimit/DyadicCauchy.lean).
[Uniform boundedness](ChargeLimit/LimitDistribution.lean) on Schwartz
space makes the pointwise limit a continuous linear functional.
[Compact frequency tests](ChargeLimit/HeatBoundary.lean) determine it
uniquely by density.

## Why every cut passes

1. At cut zero, translating all slots in a common direction leaves the
   imaginary differences unchanged for every complex parameter. This
   gives a bounded entire function and hence [exact stationarity](ChargeLimit/HeatStationary.lean).
   Integrating modulations gives zero on every multiplier vanishing at
   total momentum zero. This also excludes derivatives of a delta in
   the total momentum direction.
2. At a positive cut, if the suffix sum $p$ lies outside the closed
   future cone, [separation](ChargeLimit/HeatSeparation.lean) gives a
   weakly future $v$ with $\langle v,p\rangle<0$. Move that suffix by
   $isv$ as $s\to+\infty$. The original kernel stays bounded. On a
   compact subset of the negative half-space the compensated test tends
   to zero [in every Schwartz seminorm](ChargeLimit/PhaseDecay.lean).
   [Transport](ChargeLimit/HeatHalfSpace.lean) thus annihilates the test.
3. [Finite excision](ChargeLimit/HeatExcision.lean) handles arbitrary
   compact supports outside the cut cone. For a smooth multiplier $g$
   vanishing on the cone, use $g(p+\epsilon e_3)$ with $\epsilon>0$.
   It vanishes in a neighborhood of each point of the cone. Take the
   [Schwartz limit](ChargeLimit/HeatSpectrum.lean) and then use density
   in the remaining test. This treats contact with the cone boundary.

Finally [Fourier inversion](ChargeLimit/HeatIdentification.lean) identifies
the continued functional with $H$ on the entire real slice at $V(1)$.
Complex line uniqueness gives equality throughout the tube. The
[edge limit](ChargeLimit/EdgePairing.lean) gives the ordinary boundary
limit against every Schwartz input and uniqueness among all restricted
functionals. This last step recovers the uncompensated limit, beyond
convergence of the auxiliary dyadic readings.

This implication establishes neither reflection positivity nor any lattice
heat bounds. The estimates, the equality of ordered reads and the remaining
hypotheses of the chosen construction theorem must hold for the same data.
