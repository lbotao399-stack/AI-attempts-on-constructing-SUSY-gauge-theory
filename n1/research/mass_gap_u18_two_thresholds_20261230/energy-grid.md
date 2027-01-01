# A grid criterion for the thermal inequality and the sign of the energy

**Scope.** This is a reduction for the actual massless antiperiodic and
magnetic integrals of [the family in the graph](../lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean).
It is conditional on estimates on those integrals. A few meshes at
particular couplings cannot establish the result.

## 1. What to check

Fix a family with interval $[l,r]$ and its disk $S$. Assume the disk
partition bound, its holomorphic formulas, and the holomorphic coupling
rate. We use the positive lower rate of the real bare coupling in
`CouplingFamily`, strict positivity of $Z_A$ and the proved
nonnegative magnetic numerator at mass zero. Throughout this test $i$
is the physical period index and $V=L_i^4$. Take the **same** scalar
subtraction in both ensembles. Write

$$
 A(x)=e^{-w(x,i,N)}Z_A(x,i,N),\qquad
 P(x)=e^{-w(x,i,N)}Z_P(x,i,N),\qquad b(x)=\beta_{i,N}(x).
$$

For each cutoff $N$ divide $[l,r]$ into $N+1$ equal cells. On a cell
$[x,y]$ form

$$
 Z=-\frac3{4\pi^2 V}
       \frac{P(y)A(x)-P(x)A(y)}{b(y)-b(x)} .
$$

The coupling difference is strictly positive. The numerator cancels
the diagonal terms in the difference quotient in
[`sample`](SectorGap/GridRead.lean). No partition function occurs in
the denominator. In the following displays unmarked $A,P$ are read
at $x$. Put

$$
 R_{\eta,s,C}=(x-l)(r-x) A P
          \left(s Z A^{\eta/V}-C A P\right).
$$

For a cell statistic $q$, say $q\preceq_i 0$ if for every $\epsilon>0$,
for every sufficiently large $N$ and **every** cell at that $N$ we have
$q\le\epsilon$. The cutoff threshold may depend on the period and on the
fixed parameters of $q$. The three requirements in `EnergyGrid.Tests` are

1. For all $i$, $P-A\preceq_i0$.
2. For every $\eta>0$ there is $C>0$ such that for every $i$ and both
   signs $s=\pm1$, $R_{\eta,s,C}\preceq_i0$.
3. For each $\sigma>0$ and all sufficiently large $i$,
   $R_{1,-1,\sigma}\preceq_i0$.

Only one exponent appears in the last test. The first two quantify over
**all** periods. In particular there is no interchange of the two
large-index limits.

[`tests_iff`](SectorGap/GridEnergy.lean) identifies these three
requirements with `TwistBound ∧ EnergyGrowth ∧ EnergyNonneg`.
[`family_iff`](SectorGap/GridEnergy.lean) puts them into the exact
`FamilyEstimates` interface used in `SectorGap.of_programme`.

## 2. Why cell differences suffice

At a fixed period take *any* sequence of cutoffs. Pass to a common
subsequence for $A,P,b'$ with holomorphic locally uniform limits
$D,Q,d$. This is a three-function application of `Recon.Family.montel`.
The values $b(x)$ themselves can escape. At a limit $u$ of left endpoints
both endpoints converge to $u$. By the real mean value theorem, separately
for each function, and convergence of the derivatives on compact subsets,
the three chord slopes tend to $D'(u),Q'(u),d(u)$ along the real line.
The lower rate persists on every chord, hence $d(u)>0$.
See [Chords](SectorGap/Chords.lean) and [GridNormal](SectorGap/GridNormal.lean).

At a fixed interior $u$ with $D(u),Q(u)>0$, $P/A$ converges to
$Q(u)/D(u)$. For large indices the finite identity
[`energy_cross`](SectorGap/GridRead.lean) holds at $u$. It uses
`Recon.Family.logDeriv_of_comp` to invert the bare coupling locally.
It does not use the conclusion of `Recon.familyAnalysis` or a
`Model.Good` object, which would already assume the estimates.
The fixed-point energy tends to $e$ with

$$
 eD(u)Q(u)=-\frac3{4\pi^2V}
          \frac{Q'(u)D(u)-Q(u)D'(u)}{d(u)}=\lim Z .
$$

In particular the derivative of the scalar subtraction drops out.
With $D(u)=e^{-VH}$ we have $D(u)^{\eta/V}=e^{-\eta H}$.
Thus the limiting residual is nonpositive exactly when
$s e\le C e^{\eta H}$. If a partition value vanishes or $u$ is an
endpoint, the limiting residual is zero. The factors in front of the
parentheses are essential to this argument. The original growth and sign
statements apply only to positive limits at interior points.

* From the tests, follow any fixed interior $u$ by its containing
  cells along the given `LimitsAt` subsequence. A further extraction
  preserves each of $H$, the positive ratio and $e$ by uniqueness of
  the three limits. This yields the desired inequality for the original
  subsequence.
* Conversely, if a test fails, extract a sequence of offending cells,
  then a limit of the left endpoints, then the three holomorphic limits.
  A boundary or zero gives residual zero. Otherwise the fixed-point
  data give a literal `LimitsAt` to which the inequality applies.
  Both cases contradict the strictly positive violation.
* For the untapered thermal inequality the same two arguments use
  the difference $P-A$ directly. Taking the last cell follows the
  right endpoint.

See [GridBridge](SectorGap/GridBridge.lean) and
[GridIff](SectorGap/GridIff.lean).

## 3. Why the single negative exponent works

The disk bound supplies $H\ge-M$. Given $K$ and $\epsilon>0$, use
$\sigma=\epsilon e^{-K}$ in test 3. For $H\le K$ this gives
$-e\le\sigma e^H\le\epsilon$. Conversely, fix $\sigma>0$ and take
$C>0$ from growth at exponent $1/2$. When $H\ge2\log(C/\sigma)$,
growth gives $-e\le C e^{H/2}\le\sigma e^H$. Below that threshold
use the original sign estimate with tolerance $\sigma e^{-M}$.
The same $i$ threshold works at all couplings and for all cutoff
subsequences. See [Weighted](SectorGap/Weighted.lean).

## 4. Input boundary

In the general family the complex partition bound, one-point bound,
first-box lower bound, coupling rate, shift and the three grid tests
are still required. The [matched-scale work in PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d33ae40ba5152704ccb1af67692cca728fc53b7/n1/research/overlap_adjoint_20261205/SelectedSector/MatchedScale/FiveEstimates.lean)
derives the one-point estimate, rate and shift under its fitted history
and paired-offset hypotheses. On such a disk `tests_iff` supplies the
three remaining twist and energy arguments to that result. The
partition bound and first-box estimate still have to be provided on
that same disk. The matched-scale branch is a comparison for readers.
Its proofs are outside this verifier's dependency set.
