# Wilson energy and the two original magnetic integrals

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
`overlap-adjoint-20261205`, B02 registry, C14/C18 and XuGap U14–U16
research, adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 `/root`,
derivation, Lean formalization and checks, 29 December 2026 UTC.
[Input a002e876](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a002e87657453c850337ec0c5d6a2112a4485110).
No independent review or grade is asserted.

**What the result changes.** A smooth magnetic reference gives four
exact modes, positive finite integrals and accurate local readings.
The configurations with uniformly smooth plaquettes nevertheless
carry a vanishing share of **both** the original vacuum and positive
two-source integrals. The same region can be removed in the presence
of arbitrary unit-bounded signed test profiles. Thus a proof of
uniform interacting positivity must control a much larger set of
fields or propagate information away from the reference.

* [Lean entry](Conclusion.lean) imports the complete chain. The main
  excision results are [original_window](HotWindow.lean),
  [quadratic_window](Quadratic.lean) and [through_shell](OrderedWindow.lean).
  [sector_limits](SectorLimit.lean) compares the leading costs.
* A separate [written proof](joint_rate.md) extends the pressure
  estimate to running coupling, proves a thermal window and computes
  the sharp simultaneous smooth-face rate in six orientations.
  These additional statements have finite implementation checks.
  They are outside the Lean claims.
* [Replay and limitations](replay.md) gives commands, counts, digests
  and the distinction between the two import contexts.

## 1. Convention and prior results

Use the auxiliary periodic-spin P law, with its original magnetic seam
and bare data from [Pair (1)–(3)](../mass_gap_20261227/gap_twisted_pair_dec27.md).
Here $n$ is the microscopic side `b.side` and $V=n^4$. Write
$m=\mathrm{b.mass}$ for the positive source coefficient. The common
scale and the eigenvalue product remain exactly as in
[Original](Original.lean). The microscopic reading integrates the
ordered Pfaffian and the centered two-source density **separately**
and then takes the quotient. In fact their pointwise product is zero.

The imports include the original [reference](../overlap_adjoint_20261205/overlap_magnetic_reference_dec28.md),
[native band](../overlap_adjoint_20261205/overlap_magnetic_native_dec28.md),
[source](../overlap_adjoint_20261205/overlap_magnetic_source_dec28.md),
[fine Wilson law](../overlap_adjoint_20261205/overlap_magnetic_fine_dec28.md)
and [two-sector estimates](../overlap_adjoint_20261205/overlap_magnetic_sector_dec29.md).
In particular [common_depth](../overlap_adjoint_20261205/MagneticSector/WideThreshold.lean)
and [WideRead](../overlap_adjoint_20261205/MagneticSector/WideRead.lean)
supply fixed-width anchors and full reduced determinant bounds.
The gauge comparison also uses the [original denominator package](../mass_gap_u02_original_denominator_20261228).
The analytic antecedents are [running pressure](../overlap_adjoint_20261205/running_massless_pressure.md),
[orbit volume](../overlap_adjoint_20261205/physical_grid_orbit_mass.md)
and [one-orientation tails](../overlap_adjoint_20261205/flat_face_source_tail.md).
Those results use other observables or boundary data.

## 2. Formal finite statements

All names below are under `XuGap.MagneticGrid.WilsonPatch`.
The allowed sides include $32\,3^i3^l$ once $l$ is sufficiently
large independently of $i$. For a fixed `PatchChoice` write
$K_0=3^{p.j}$ and use `gridProbe` with phases $0,\pi$.

### Original sign and source

[patch_theorem](Conclusion.lean) gives a nonempty choice of reference
and a simultaneous threshold at each stationary price $W$.
On the link ball of radius $n^{-4}$, the Haar measure is at least
$(1/(5832n^{12}))^{4V}$. [Index](Index.lean) proves for the actual
fine Wilson sign the slack bound $1023/1024$, trace $-8$, occupied
rank $6V-4$, positive-chiral kernel of dimension four and opposite
and reduced singular-value floors $\varepsilon/(96n)$ and
$\varepsilon/(192n)$. It retains the point estimates and the paired
reader. For every scalar $t$, the signed reading is exactly
$$
 \mathrm{doubleRead}(K_0,t,A)=t^2\,\mathrm{volumeRead}(A)\,
 \mathrm{probe}(p,A),\qquad
 \mathrm{volumeRead}(A)\ge(p.c/n)^{6V-4},\qquad
 \mathrm{probe}(p,A)\ge1/32.
$$
See [BareEquality](BareEquality.lean), [Normalizer](Normalizer.lean) and
[canonical](Conclusion.lean). The proof retains the paired order
when passing between bases. [normalized_compare](Comparison.lean)
bounds the variation of the normalized four-mode reading by
$24\cdot14\,\mathrm{spread}/n$ for nonnegative unit tests under the
displayed smallness condition. This comparison is local to the ball.
The terminal witness in `patch_theorem` quantifies over supplied
`Stationary G W`. The theorem does not produce an interacting graph.

[microscopic](Conclusion.lean) gives positivity and explicit two-sided
bounds for the original quotient for every `Micro S` with $4\mid S.n$
and sufficiently large `b.k*b.N`. [chain_bounds](Original.lean)
transports the integrated lower estimate through each actual `Chain`.

### The Haar estimate and periodic links

Let $w$ be the original collar, $H_\beta=(e^\beta w(1))^{6V}$ and
$E=\frac12\sum_f\|1-W_f\|^2$ with the fundamental lifted squares.
[GaugeSlope](GaugeSlope.lean) and [GaugePrice](GaugePrice.lean) use
the squared translation difference of the collar autocorrelation
to obtain a quadratic local loss. For $x=\operatorname{tr}(u)/2$
and normalized $SU(2)$ Haar let $J(\beta)=\int e^{\beta(x-1)}$.
The three one-parameter rotations in [HaarFlow](HaarFlow.lean)
give $\beta\int(1-x^2)e^{\beta(x-1)}=3\int x e^{\beta(x-1)}$.
[HaarBound](HaarBound.lean) derives
$(2\beta+3)J'+3J\le0$ and $J(\beta)^2(2\beta+3)^3\le27$ for
$\beta\ge0$.

For a nonzero endpoint $z$ choose its least nonzero axis $h$.
Use each of its three incoming $j\ne h$ links as pivot for the
$hj$ face with opposite corner $z$. [TreeTime](TreeTime.lean)
places the links in bands $2(4-h)$ if $h<j$ and $2(4-j)+1$
otherwise, with zero-based axes. Within each band use the sum of
the endpoint coordinates. This extra band order handles the wrap
that breaks address order alone. [TreeFace](TreeFace.lean) proves
the triangular condition and injectivity. Reverse integration in
[HaarFaces](HaarFaces.lean) gives the factor $J(\beta)^{3V-3}$.
The bound holds with the fixed seam via [GaugeLaw](GaugeLaw.lean).

For the lower side [FrameMean](FrameMean.lean),
[FrameBound](FrameBound.lean) and [OrbitPrice](OrbitPrice.lean)
integrate tents over site frames and control their multiplicity on
a rooted tree. This saves $V-1$ link volumes. For the untwisted
**gauge-only** mass [pressure_limit](PressureLimit.lean) proves
$-\log(\mathrm{gaugeMass}/H_\beta)/(V\log(1+\beta))\to9/2$
jointly as $\beta,n\to\infty$.
[thermal_interval](ThermalWindow.lean) bounds the sum of the
two gauge-only tails outside $bV<\beta E<BV$ by $2e^{-V}$ for
$\beta\ge1$, $n\ge2$ and $\log(1+\beta)\le V$.

### Both interacting columns

[ColorSea](ColorSea.lean) transports the Wilson sign for arbitrary
spin weights. [ColorRoster](ColorRoster.lean), [ColorSpace](ColorSpace.lean)
and [ColorSource](ColorSource.lean) transport the paired exterior states.
The two color sums use the real orthogonal adjoint representation at
each insertion, with coincident sites allowed. This justifies orbit
averaging of the ordered readers. Together with [OrbitPair](OrbitPair.lean)
the wide radius $1/(Mn)$ now costs
$\mathrm{linkPrice}(8Mn)^{3V+1}$. Paying $4V$ independent volumes here
loses the leading power needed below.

Let $I_z$ be the original integrated column and write
$s_0=1$, $s_2=m^2(3V)^2$. For $\beta\le Bn^2$ at a common late depth,
[SectorBudget](SectorBudget.lean) and [ColumnTilt](ColumnTilt.lean)
give a constant $K=K(p,M,B)$ with
$$
 e^{-V(9\log n+K)}
 \le I_z/(s_z H_\beta)\le J(\beta)^{3V-3}.
$$
Put
$$
 X(u)=9\log n-\tfrac92\log(1+u)+K+\tfrac32\log27+\tfrac92 B,\quad
 c=\exp[-\tfrac23(\tfrac12\log27+|K|+14)].
$$
[original_log](ColumnPressure.lean) bounds
$|\log(I_2/I_0)-\log s_2|\le V X(\beta)$.
Along a fixed `Boxes` family, any diverging cutoff and any period
indices with the above budget and $\log(1+\beta)/\log n\to2$,
[sector_limits](SectorLimit.lean) gives
$-\log(I_z/(s_zH_\beta))/(V\log n)\to9$ in both columns. The residual
log quotient at this scale tends to zero.

[ColdScale](ColdScale.lean) tilts to $n^2/c$ for the low event.
[HotScale](HotScale.lean) tilts to $\beta/2$ for the high event.
[original_window](HotWindow.lean) removes their union
$$
 E\le c n^2\qquad\text{or}\qquad \beta E\ge2(2+X(\beta/2))V.
$$
For $0<Dn^2\le\beta\le Bn^2$, [quadratic_window](Quadratic.lean)
reduces the retained shell to $c'n^2<E<C'n^2$ with fixed constants.
[smooth_removal](RemovalLimit.lean) also covers any measurable set
with a fixed bound $D/n^2$ on every fundamental plaquette chord.

More precisely, [negligible](SourceTail.lean) bounds the integral of
the absolute vacuum density on the removed set by $e^{-V}I_0$.
For **every** two real profiles bounded by one at the sites the
integral of the absolute source density there is at most $e^{-V}I_2$.
Let $Y$ be the two complex normalized readings, first the fixed probe
then the requested profiles. Let $Y'$ exclude the same event in both
numerators and in their common denominator. [stable](RemovalLaw.lean)
ensures a positive retained denominator and the product-norm estimate
$$
 \|Y'-Y\|\le4e^{-V}\|Y\|.
$$
The probe coordinate matters when the second reading cancels.
[same_limit](RemovalLimit.lean) proves equivalence of finite limits
for families over a filter with diverging side and eventual stability.
[through_shell](OrderedWindow.lean) specializes to the original
`inOrder` filter, allowing moving unit tests, with cutoff first.
This preserves any such limit. It does not establish its existence.

## 3. Remaining supplier

One needs interacting marked and vacuum bounds on the retained
fields, uniform after the same history and wave normalization. The
volume-order log error above still permits exponentially different
relative masses. The physical AP comparison, the actual full
stationary hierarchy, the continuum and volume limits and the
[unconditional gap gate](../mass_gap_formal_20261227/COMPLETION.md)
remain open here. No change to either official score follows.
