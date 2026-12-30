# From weak magnetic fields to local readings

All results on this page have Lean statements in the linked files.
The [scope record](README.md) identifies sources, related proofs and
the distinction between the physical and unit-torus estimates.

## 1. Reconstructing a smooth section from scalar measurements

Let $D_\varepsilon=\sum_i G_i\nabla_i$ with the original Euclidean
Clifford matrices, the adjoint magnetic winding, and the perturbed
connection of [Reference §1](../overlap_adjoint_20261205/overlap_magnetic_reference_dec28.md).
[Test fields](SmoothFiber.lean) are smooth twisted sections on the cover.
[Theta](Theta.lean), [SmoothMatrix](SmoothMatrix.lean) and
[Clifford](Clifford.lean) keep this class stable under covariant
differentiation and Clifford multiplication. The inner product is
complex linear in the second argument. A [weak zero mode](WeakAction.lean)
is an $L^2$ field $X$ on the half-open unit cell satisfying
$\int\langle X,D_\varepsilon v\rangle=0$ for all test fields.

For every fixed test $v$ take the ordinary torus Fourier coefficients
$a_k(v)$ of $\langle X,v\rangle$ on that cell. Test with each
$e_{-k} G_i v$, multiply by $k_i$ and sum. The Clifford relation
cancels the mixed terms. With $h_k=1+\|k\|_\infty$,
[ScalarGain](ScalarGain.lean) gives
$$
 \left(\sum_i k_i^2\right)|a_k(v)|
 \le h_k \sum_i |a_k(D_\varepsilon(G_i v))| .
$$
The factor $2\pi$ can be discarded in this inequality. Start with
the $L^1$ bound and use $h_k^2\le2(1+\sum_i k_i^2)$ to iterate
for every power of $h_k$, including at $k=0$. Each step uses
only finitely many new smooth tests. [RapidSeries](RapidSeries.lean)
and [Descent](Descent.lean) give a smooth periodic scalar reading
representing the original pairing almost everywhere.

[Deck](Deck.lean) cancels the central cocycle in the adjoint action.
[Probe](Probe.lean) forms a twisted test by translating a local
constant vector times a smooth bump. In the ball of radius $1/8$
it is the prescribed vector. There is a quantifier issue here.
Separate almost-everywhere identities for uncountably many tests
cannot be intersected. [Joint](Joint.lean) and [LocalRead](LocalRead.lean)
use a finite local frame and one specified additional test at a time.
The periodic scalar identities and continuity extend the resulting
local equalities pointwise. [Glue](Glue.lean) reconstructs the section
on the cover with the correct winding and proves agreement on the cell.
The periodic current in [Differential](Differential.lean) gives the
Green identity in [Green](Green.lean), and testing the resulting
smooth derivative detects its zero norm. Conversely a smooth
harmonic field solves the weak equation. Thus [weak_regular](Operator.lean)
gives a unique smooth representative for every real $\varepsilon$.
[kernelIso](SpaceIso.lean) identifies the submodules linearly.

## 2. Closed graph and the pole

For an admitted selection $s$, put $g=s.\varepsilon/96$ and
$P=\mathrm{limitingProjection}(s)$. [Projection](Projection.lean)
uses the original [CellKernel](../overlap_adjoint_20261205/MagneticLimit/CellKernel.lean)
to match the weak space with the common projection range of
complex dimension four. [Distribution](Distribution.lean) writes
$DX=Y$ as $\langle X,Dv\rangle+\langle Y,v\rangle=0$ on the cell.
[CoreRange](CoreRange.lean) identifies the annihilator of the smooth
range with the kernel. On smooth sections orthogonal to the kernel
the original complement bound gives $g\|X\|\le\|DX\|$.
Given $Y\perp\ker D$, approximate $Y$ by smooth images, subtract the
projected kernel parts of the preimages and apply this estimate to
differences. [ClosedGraph](ClosedGraph.lean) makes the reduced
preimages Cauchy. [Fredholm](Fredholm.lean) proves the equivalence
of the graph closure and the distributional graph, including existence
and uniqueness on the orthogonal complement.

The bounded [Green operator](GreenOperator.lean) is skew, vanishes on
the kernel and has norm at most $1/g$. The [contraction](Puncture.lean)
on the complement constructs the regular term. For $0<|z|<g$,
[Resolvent](Resolvent.lean) and [Residue](Residue.lean) prove
$$
 (z-D)^{-1}=z^{-1}P-R(z),\quad
 \|R(z)\|\le (g-|z|)^{-1},\quad
 \|z(z-D)^{-1}-P\|\le |z|/(g-|z|).
$$
In particular $z=g/(n+1)$ gives $1/n$. [PoleRead](PoleRead.lean)
combines this with the original projection estimate. The comparison
is between a lifted finite four-mode projection and the **scaled**
continuum resolvent. It makes no claim about the entire unscaled
finite inverse.

## 3. Quantitative continuation

Work on the cover. Write $q=|x-a|_2^2$, $D_0=\sum_iG_i\partial_i$
for the flat operator in this paragraph, $B=\sum_i(x_i-a_i)G_i$,
and $A=(x-a)\cdot\partial+2$. On compactly supported smooth fields
$A$ is skew, $BD_0-A$ is symmetric and they commute. See
[PolarAdjoint](PolarAdjoint.lean) and [EulerAlgebra](EulerAlgebra.lean).
For $c>0$ let
$$
 w=\exp(t[\log(1+(q+c)^{-1})-\log(1+d)]),\qquad
 \beta=-2tq/((q+c)(q+c+1)).
$$
Here $\beta$ denotes a radial derivative. The commutator with
multiplication by $\beta$ is multiplication by
$t\,G(q)$, where
$$
 G(q)=4q(q^2-c^2-c)/((q+c)(q+c+1))^2.
$$
The identity follows by differentiation in [BetaEuler](BetaEuler.lean).
Applying the real inner product cross term to the conjugated
operator gives [the weighted estimate](Carleman.lean)
$$
 t\int G(q)|wv|^2 \le \int |w BD_0v|^2 .
$$
The gain can be negative near the center. The qualitative proof in
[Continuation](Continuation.lean) places this part within a ball
where the field vanishes. It proves that a twisted harmonic section
vanishing on any nonempty open set is zero, for arbitrary real
$\varepsilon$.

For the uniform estimate take $0<z\le1$, $c=z^2/4$ and
$d=(16+c)^{-1}$. Use
$v=\mathrm{ramp}(q/z)(1-\mathrm{ramp}(q/16))u$, where ramp is
zero below one and one above two. On $z\le q\le32$,
[ScaleGain](ScaleGain.lean) proves $G(q)\ge q/4096$.
The amplitude is bounded by $(5/z^2)^t$. It is at most one on
$q\ge16$. On the part of the cell away from the inner transition,
the weighted $q$ controls the unweighted norm as in
[CellBound](CellBound.lean). The derivative of the window is
confined to the two transition annuli.

For $\varepsilon\in[-1,1]$, [UniformField](UniformField.lean)
bounds the lower order term on one compact cover ball, uniformly
in the center $a\in[0,1]^4$. [CoverIntegral](CoverIntegral.lean)
bounds the outer cost by finitely many translates of the cell
mass. If $C$ is the squared potential bound and $L$ the ramp slope
bound of [Price](Price.lean), let
$K=2L^2\,\#\mathrm{translates}+1$. Choose a positive integer $t$
with $4K+2C\le t/4096$. The gain absorbs the potential and the
outer transition. [Observability](Observability.lean) proves
$$
 \frac{z^{4t}}{(K+2L^2)5^{2t}}\int_{\rm cell}|u|^2
 \ \le\ \int_{q\le2z}|u|^2 .
$$
The integral on the right is over the cover. [Inset](Inset.lean)
places an interior disk inside a plateau near a cell boundary.
This avoids silently counting mass outside a nonperiodic test box.

## 4. Ordered readings and the common resolution condition

Let $x,Jx,y,Jy$ be paired orthonormal lines in the four-dimensional
mode space, with antiunitary partner $J$. For two real profile
multipliers $F,G$ put $b=\langle y,Fy\rangle$,
$c=\langle x,Fy\rangle$, $d=\langle x,FJy\rangle$ and
$u=bx-\bar c y-\bar d Jy$. With the original alternating signs,
[Ordered](Ordered.lean) proves for the complex reading $W$
$$
 b^2W=b\langle u,Gu\rangle+\langle y,Gy\rangle\langle u,Fu\rangle.
$$
If the two forms are bounded below on the mode space by $r,t>0$,
then $\|u\|^2\ge b^2$ and [PairBound](PairBound.lean) gives a
real value $W\ge2rt$. [Profiles](Profiles.lean) treats every
nonzero nonnegative continuous profile. [PositiveFamily](PositiveFamily.lean)
gives common lower constants over the admitted selections.

[PeriodicCap](PeriodicCap.lean) uses
$1-\mathrm{ramp}(\sum_i(1-\cos(2\pi(x_i-a_i)))/\delta^2)$.
For $0<\delta<1/2$ the function is one on the ball of sup radius
$\delta/32$ and supported in the periodic box of radius $\delta$.
Taking $z=\delta^2/32768$ after moving into the cell yields common
constants $c>0,N>0$ with reading at least $2c\delta^N$ in the
continuum. [CapBox](CapBox.lean) and [Resolution](Resolution.lean)
bound the sampling error using both the $1/n$ projection error and
an oscillation bound $D/(n\delta^2)$. A sufficient resolution is
$n\delta^{N+2}>P$. The wide microscopic ball requires also
$M\delta^N>P$. [Width](Width.lean) controls the ceiling in $M$.
The [shared clock](SharedClock.lean) includes the terminal side and
therefore covers $\delta=(1+\lceil\log^2 x\rceil)^{-k}$ for any
fixed positive integer $k$ when the initial side is bounded by a
constant times `blockRadius x`. [Separated](Separated.lean)
keeps separated test supports for fixed distinct centers modulo periods.

The physical pair instead uses resolution on the microscopic side.
[PhysicalFloor](PhysicalFloor.lean) inserts a small periodic cap
under each scaled physical profile, of height and physical radius
chosen just once. The cap has its center in the central cell region,
so no additional translate affects the comparison. The ordered
entries of the original two-source integral are nonnegative even on
the diagonal. [MonotonePair](MonotonePair.lean) compares the two
integrals directly with the same positive vacuum. This is why a bound
for the caps can be used for arbitrary fixed physical test shapes.
The [physical theorem](README.md#the-physical-statement-in-detail)
does not require the terminal side to resolve such a small cap.

## 5. What is used from the stationary history

The [U03 roster input](../mass_gap_u03_actual_curved_stationary_countable_roster_20261229)
supplies formal contracts. For any `OriginalHistory r` and valid
history $z$ take the original `NativeRows` with terminal price
$r.\mathrm{terminalCost}(z)$, exponent $r.a$, local bound $C/n^2$
and winding bound one, with $C\ge0$. The projected graph
$C_H(G)=(1-H)GH$, $G=\mathrm{rows.raw}$, must be $J$-real.
Here $H$ is the width-dependent occupied projection at the same
seamed field. [HistoryBand](HistoryBand.lean) proves stationarity
of the spin average with `historyPrice` and exact equality of
the projected graphs. [HistoryIdentity](HistoryIdentity.lean)
transports the full witness, including every occurrence of the
operator. The raw matrix itself need not equal its spin average.

For two countable families of degrees one and two, [HistoryRoster](HistoryRoster.lean)
proves absolute convergence from the native bounds and identifies
the raw read as the sum of both families. The smallness follows from
$2C\le n$ at late depth. [HistoryLabels](HistoryLabels.lean) uses
paired marks for reality. [HistoryJets](HistoryJets.lean) also
provides sufficient phase and Taylor conditions. [HistoryRead](HistoryRead.lean)
and [HistoryCaps](HistoryCaps.lean) give the fixed and moving
reading estimates under the indicated assumptions.
The [conclusion](Conclusion.lean) compares the raw-row mode
projection to the scaled continuum inverse within
$(\mathrm{readRate}+1)/n$ and proves convergence of every paired
reading to the same strictly positive value for fixed active tests.
No existence of the required history, rows or running interacting
estimates is built into these implications.
