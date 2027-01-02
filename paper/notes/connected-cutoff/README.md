# Finite comparisons for Steps 05 and 14

[Referee branch](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639)
at 886cfeabfa1d5407e5c06ebb1895c4e19ae4b608, issue #305.
Operator Li Botao. Derivations and code by OpenAI Codex, internal AI work.
The comparisons use the target two-link adjoint transport. No physical mass gap
is assumed. Both steps remain open.

[Two-point contact terms](TwoPointTerms.md) express the ambiguity
as a finite sum of normal derivatives on the diagonal.
[Energy selection](EnergyLimits.md) proves the sign estimate and the
period argument under their stated analytic inputs, and derives the
vacuum condition for covariant adjoint charges.

[Strength bounds](StrengthBounds.md) relate the squared two-point
reading of the fermionic fields to the bilinear reading at the same
sites and to the second mass coefficient after smearing.
[Tempered extensions](CollisionLimits.md) and [translation invariance](InvariantLimits.md)
give an extension on the full Schwartz space from power bounds on
separated windows.

[Short mass prefixes](ShortPrefix.md) give a bound through order $k+1$
for $k$ mixed columns. [Strip estimates](StripEstimates.md) give two
comparisons on the original Wilson law for the graded reflection form.

[Reflection](Reflection.md) covers the physical crossing, mixed field
products, the mass derivative and the connected boundary estimate.
[BroadCriterion.lean](BroadCriterion.lean) gives a
[conditional result for fixed or increasing periods](Reflection.md#fixed-periods-and-overlapping-time-projections)
on separated insertions, allowing overlapping time projections.

[The chiral source](ChiralMass.md) treats all mass orders, the axial
selection rule, and the unresolved uniform bounds.
[OddComparison.lean](OddComparison.lean) proves exact equality to zero
for the two regulators and their centered difference for every odd
time-ordered product of renormalized chiral bilinears on the
admissible lattices of the index theorem.

[ColourContacts.lean](ColourContacts.lean) gives the exact second and
third coincident insertions. [PrefixMoment.lean](PrefixMoment.lean)
bounds all mixed columns at k sites by mass coefficients through
order 4k. [ChargeBound.lean](ChargeBound.lean) gives the corresponding
bound by one ordinary charge moment.
[MeshPrefix.lean](MeshPrefix.lean) propagates this finite-order control
through the mesh. [SusceptibilityLaw.lean](SusceptibilityLaw.lean)
cancels the common volume term in the full second moment of the sharp
and smooth laws.
[OrderedCorrelation.lean](OrderedCorrelation.lean) bounds the strictly
time-ordered bilinears by the single mass coefficient of the same order,
using [positivity of each signed product](ChiralMass.md#positivity-for-every-independent-signed-insertion).
[WindowLaws.lean](WindowLaws.lean) extracts one common subsequence for
both bilinear sectors under [localized bounds](ChiralMass.md#a-common-subsequence-on-separated-windows).

[WilsonSector.lean](WilsonSector.lean) proves an explicit [lower bound on the zero-index probability](ZeroSector.md) for the massive, strip-weighted Wilson law.
[SectorSlope.lean](SectorSlope.lean) isolates the remaining estimate on paired small singular values.
[SectorWilson.lean](SectorWilson.lean) bounds each signed sector by the neutral one times $1+28/N$.
[NeutralPower.lean](NeutralPower.lean) gives a [larger conditional disk](ZeroSector.md#improved-conditional-radius).

[WindowRows.lean](WindowRows.lean) and [WindowComparison.lean](WindowComparison.lean)
reduce this comparison to [one probe per window and countably many tests](ChiralMass.md#recovering-the-variation-with-one-test).
[MassOverlap.lean](MassOverlap.lean) and [OverlapPath.lean](OverlapPath.lean)
bound the mass ratio using [the common mass of both gauge densities](ChiralMass.md#common-mass-of-the-two-gauge-densities)
and the second coefficient. The required reverse conditional estimates remain open.

[MeshLimit.lean](MeshLimit.lean) proves one common sharp cutoff
subsequence for all countably indexed periods, each fixed observing
level and every continuous gauge test pulled to the fine lattice. See
[the scope of the limit](Occupied.md#11-common-ultraviolet-limits-for-scalar-gauge-tests)
and the projected error for general insertions.

[MeshCommon.lean](MeshCommon.lean) extends this to every bounded measurable
gauge test under an eventual bound on the coupling times the penalty at
each retained level. The limit marginal and gauge Haar measure have
the same null sets at that level.

[Compensation.md](Compensation.md) derives a bound before division from the
finite action estimates. It yields a common subsequence for the compensated
partition and all retained operator numerators, with the normalized
conclusion at periods where the limiting partition is nonzero.

[MeshOperator.lean](MeshOperator.lean) and
[MeshAgreement.lean](MeshAgreement.lean) extend the same subsequence
to integrable Fock operators under a uniform normalized vector bound.
[MeshRecovery.lean](MeshRecovery.lean) gives the residual estimate
still required to reconstruct the local fields. See
[Occupied, §§14–15](Occupied.md#14-integrable-operators-on-the-tagged-fock-space).

[MeshRelative.lean](MeshRelative.lean) upgrades the projected gauge
limit to uniform relative control of all measurable events at each
fixed period and level, including cutoff-dependent events of vanishing
probability. The same subsequence works throughout.

## A heat comparison with the local action retained

For regular links the Hermitian Wilson kernel $H$ obeys $H^2\ge 1/2$.
This is a one-particle cutoff estimate. [TargetHeat.lean](TargetHeat.lean)
bounds the additive-mass kernel error by $|m|+\exp(-u\sqrt{1/2})$.
The marked Berezin estimate uses polynomial coefficients even at zero modes.
Its Lipschitz constant is finite at fixed lattice size and can depend on the word and size.

[LocalTrace.lean](LocalTrace.lean) uses the port's polynomial projector
$P_k$ and proves locality of $H(2P_k-1)$ with radius $2+2k$ on gluino links.
Write $L$ for half the trace of $\log\cosh(uH/2)$. Uniformly in regular fields and cuts,

$$
\begin{aligned}
L_k&=\tfrac u4\operatorname{ReTr}[H(2P_k-1)]-6N^4\log 2,\\
|L-L_k|&\le 6N^4\left(e^{-u\sqrt{1/2}}+4096u(511/512)^k\right).
\end{aligned}
$$

[HeatAllOrders.lean](HeatAllOrders.lean) chooses $u=8(\log N)^2$ and
$k=\lceil3072(\log N)^2\rceil$ once for all words. Then $(2+2k)/N\to 0$.
For $p\in\mathbb N$ and $\log N\ge p+7$, $|L-L_k|\le196614/N^{p+1}$.

[MarkedLimit.lean](MarkedLimit.lean) applies to integrable marked and
oriented vacuum densities $F,V$ **already containing the local factor**
$e^{L_k}$, with $V\ge0$ and $\int V>0$. For $r=\exp(L-L_k)$, it proves

$$
\left|\frac{\int rF}{\int rV}-\frac{\int F}{\int V}\right|
\le \left(e^{393228/N^{p+1}}-1\right)\frac{\int |F|}{\int V}.
$$

The measure may vary with $N$ and must give full measure to regular backgrounds.
Tilted integrability follows from continuity on that set and the uniform bound.
If the last ratio is bounded by $C N^p$, the right side is at most
$786456C/N$ for $N\ge786456$ and the preceding logarithmic threshold.
[MinorBounds.md](MinorBounds.md) reduces the growth bound for all fixed
physical columns with polynomial row sums to a single massive-to-massless
partition ratio at polynomial inverse mass. That ratio and the matching
of the retained term under the flow remain open.
[MassBounds.md](MassBounds.md) proves equivalence of that ratio bound,
a uniform bound for all integrated mass coefficients, and a zero-free
complex disk of inverse-polynomial radius on the same gauge law.
[MinorLimit.lean](MinorLimit.lean) combines the zero-additive-mass
heat replacement with the trace comparison under the same bounds.
The normalized error then decays faster than every fixed inverse power
uniformly in the positions, including joint tests of polynomial total
absolute weight. The two flat backgrounds in
[FlatHolonomy.md](FlatHolonomy.md) exclude deleting the heat factor by
pointwise scalar and plaquette retuning alone.
[FlatGram.md](FlatGram.md) gives a strictly negative reflected expectation
on the original Wilson law for a continuous gauge-invariant coefficient
using both shared planes at side two. Its [exact matrix check](flat_gram.py)
and [Lean sign proof](FlatGram.lean) concern different steps of the argument.
[FlatCircle.md](FlatCircle.md) extends the strict failure to every even side
and bounds the negative part on the normalized flat holonomy circle.
[FlatCircle.lean](FlatCircle.lean) proves the quadratic bound given the
Fourier representation and harmonic estimates. The separated continuum
tests in Step 05 remain open.

## Paired evolution and boundary support

[Reflection.md](Reflection.md) proves the mixed generator positivity theorem
with two exact exponential layers, a whole intervening insertion, and integration
over half configurations. It also isolates the boundary strip in the local
trace comparison and proves the exact Wilson disintegration on the doubled links.
[PlaneTransfer.lean](PlaneTransfer.lean) splits the actual Wilson generator
into the two reflected diagonal blocks and the two crossing terms. The
pair seed splits exactly in this same time reflection frame.
[CrossPhysical.lean](CrossPhysical.lean) factors both crossings, including
the cut signs, and proves nonnegativity of the full normalized **strip-tilted
heat** form on [positive-time test words](WordPair.lean) of either fixed
parity. [The centered comparison](Reflection.md#quantitative-error-on-the-target-at-the-original-seam)
isolates the exact boundary correction to the original expectation and
bounds the remaining error under a zero-free disk on the tilted law.
The removal of this tilt from the normalized functional is open.

[Thermal.md](Thermal.md) identifies the complete finite-time transfer matrix
element with the oriented heat Gaussian in Paper.Target, including the scalar
and the actual positive vacuum. The normalized transfer integral equals the
heat ratio under the strip-tilted Wilson measure. The proof allows massless
zero modes and arbitrary ordered insertions.

## Gauge action and comparison on ordered words

[GaugeAction.md](GaugeAction.md) derives the real trace polynomial for the actual
SU(2) curvature residual. The port and target masks, link orientations and
restricted Haar probabilities agree. The endpoint in the limit theorem now
includes the sixth-order correction and the charge-conjugate average.
[GramCutoff.lean](GramCutoff.lean) verifies the full complex Gram inequality
for the positive-type plaquette factor. [GramWeight.lean](GramWeight.lean)
proves oriented positivity and integrability for its doubled lattice law.
The finite comparison accepts either this concrete factor or any IsCutoff.
[GramAdmissible.lean](GramAdmissible.lean) proves the global smooth trace
extension and `IsCutoff` for the autocorrelation itself. For any positive
support budget the same normalized weight works for all finite tests,
inverse couplings and periods. The Wilson positive-type assertion uses
nonnegative inverse couplings. The finite oriented partition function is
positive for every real inverse coupling.


[TargetCutoff.lean](TargetCutoff.lean) proves nonvanishing of the oriented
vacuum integral restricted to any neighborhood of the trivial field.
[ConnectedCutoff.lean](ConnectedCutoff.lean) telescopes nested restrictions
using the smaller-domain mean and the larger-domain denominator.
[Retuned.lean](Retuned.lean) separately permits different couplings and
full field mixing matrices. For marked densities $F,G$ with vacuum
densities $V,W$ and $q=\int G/\int W$, the error is

$$
\frac{\int F}{\int V}-q=\frac{\int[(F-G)-q(V-W)]}{\int V}.
$$

The formula keeps the interior weight difference. Every ordered word is
allowed, with repetitions, coincident positions and the original test.
The sharp constraint has $0<t\le 1/2000$. A smooth plateau is used only
to show existence of its integral. [PositiveType.lean](PositiveType.lean)
proves the three-point obstruction to using a plateau as the physical
positive-type factor. [PositiveCutoff.md](PositiveCutoff.md) gives a
smooth positive-type choice and the real trace extension analytically.

[Paper/RetunedLimit.lean](Paper/RetunedLimit.lean) gives the exact whole-test
comparison criterion, then transfers a product limit on a single sequence.
[Paper/OrderedCumulants.lean](Paper/OrderedCumulants.lean) tracks fermion
permutation signs. [Paper/RetainedCumulants.lean](Paper/RetainedCumulants.lean)
and [Paper/LatticeCumulants.lean](Paper/LatticeCumulants.lean) require
Cauchy retained readings and explicit bounds for each connected subword.
These hypotheses and the vanishing centered difference still need estimates
on the actual fitted trajectory. [Occupied.md](Occupied.md) derives the sharp endpoint directly from
the native occupied ket, with the signs, mass orientation and ordered
sources fixed. The remaining estimates concern the evolution of these
insertions, joint test bounds and the compensated vacuum limit.

## A microscopic test that separates the regulators

[HiddenLimit.lean](HiddenLimit.lean) evaluates a bounded gauge-invariant
test of the **original massless vacuum**. At side $2N$ let the event
be that every oriented Wilson face has operator distance at most $t$
from the identity. For every fixed smooth paper cutoff $w$, there is
a positive threshold independent of volume and coupling. Below that
threshold, for positive $t$ and nonnegative $\beta$, the probability obeys

$$
P_{N,\beta,w}(\mathrm{collar}) \le
\left(1+4^{-6}\exp(-48\beta t^2)\right)^{-N^4}.
$$

On the tower $N=M L^j$, $L>1$, with $x_j=x_0+jb$, $x_0\ge 0$,
$b>0$, the paper radius `scaleRadius` and $0\le \beta_j\le 2x_j$ eventually,
the bound is at most $\exp(-N^3/8192)$ for all sufficiently large
$j$. For the sharp cutoff the same probability is exactly one even
when the real coupling and smooth trace action change with each level.
The difference tends to one. A proof of universality through vanishing
total variation of the microscopic laws is therefore impossible in
this regime. The test depends on the ultraviolet links. The result
does not decide convergence on retained fields or of local correlations.

[HiddenLinks.lean](HiddenLinks.lean) selects a direction-zero link
at each displaced fine site. These links are absent from both the
two-link fermion transporter and every field insertion. Their six-face
sets are pairwise disjoint, including when the fine side is two.
[HiddenMove.lean](HiddenMove.lean) translates one link by a group
element at distance $3t$. When its six faces satisfy the test, all
six distances after the move lie in $[2t,4t]$. Each modified face
retains at least $\exp(-8\beta t^2)/4$ of its Wilson weight.
[HiddenPacking.lean](HiddenPacking.lean) integrates the cost by
induction over sites. It uses no independence of the plaquettes.
[HiddenVacuum.lean](HiddenVacuum.lean) factors out the same
`massIntegral` on every event, using Step 03 for the orientation and
strict positivity of the partition function. [HiddenColumn.lean](HiddenColumn.lean)
proves the unnormalized inequality for the integral of the absolute
value of any ordered column, including columns with zero integral.

## Integrating the selected links before comparing fields

[HiddenEliminate.lean](HiddenEliminate.lean) proves exact equality with
`latticeCorrelation` after integrating out all $N^4$ selected links.
The result holds for every ordered word, every mixing matrix and every
smearing. It applies to the paper's fixed smooth cutoff and to a
sharp cutoff with any smooth real trace action. The proof also works
when the full insertion is integrable but its separate factors have
no integrability estimate.

For one selected link $x$, let $P_p(g)$ be the holonomy of its face
$p$ after left multiplication of that link by $g$. With the original
one-face weight $W$, the replacement for the six factors is

$$
\int_{SU(2)} \prod_{p\in\mathrm{hiddenFaces}(x)} W(P_p(g))\,dg.
$$

The replacement depends only on the surrounding links. Each of the
six $P_p$ separately sends normalized Haar to normalized Haar.
[HiddenPenalty.lean](HiddenPenalty.lean) proves, for any two of the
faces $p,q$ and every surrounding configuration,

$$
\int \prod_{r} W(P_r(g))\,dg
+\frac{1}{6}\int \big(W(P_p(g))^3-W(P_q(g))^3\big)^2\,dg
\le \int W(g)^6\,dg.
$$

Indeed, in the arithmetic mean of six sixth powers replace the two
selected terms by two copies of the product of the corresponding
cubes. The product of the six terms is unchanged and the sum drops
by the displayed square. Apply AM–GM and integrate. The coefficient
$1/6$ is sharp for the pointwise inequality, by taking only one of
the six entries positive.

[HiddenFactored.lean](HiddenFactored.lean) extracts the strictly
positive factor $\left(\int W^6\right)^{N^4}$ in both the numerator
and the vacuum, where it cancels exactly. The remaining factor for
each selected link is in $[0,1]$.
[HiddenStaple.lean](HiddenStaple.lean) proves it equals one for
six flat faces. Each face has a unique link multiplier bringing its
holonomy to the identity. If the support lies in the ball of radius
$t$ and two such multipliers have chordal distance greater than $2t$,
the remaining factor vanishes.

[HiddenCompare.lean](HiddenCompare.lean) compares the resulting
interaction for the paper's smooth and sharp weights at any common
exterior configuration. Write $W$ and $V$ for the full single-face
weights, including the exponentials. Uniformly in the side and in all
surrounding links, the absolute difference of the two star ratios is
at most

$$
6\left\|\frac{W}{\|W\|_{L^6(\mathrm{Haar})}}-
          \frac{V}{\|V\|_{L^6(\mathrm{Haar})}}\right\|_{L^6(\mathrm{Haar})}.
$$

[HiddenStability.lean](HiddenStability.lean) replaces the factors one
at a time. Divide the changed factor by any number strictly above its
sixth-power norm. The integral of the absolute value of each resulting
product is at most one by the six-term AM–GM inequality.
The bound concerns one link. Multiplying it by the number of removed
links does not establish convergence of connected correlations.

[Matched.md](Matched.md) gives a summable error for this comparison on
the native schedules. The smooth inverse coupling differs from the
prescribed hard one by a single constant fixed by the trace profile.
[PriceMonth.lean](PriceMonth.lean) bounds the full six orders of native
left derivatives of the healthy-face correction in the same comparison.
[PriceSchedule.lean](PriceSchedule.lean) gives a gauge activity
representation valid on either side of the wall. Both per-site activity
budgets are arbitrarily small compared with the preceding mesh allowance
at late levels. [PriceJoined.lean](PriceJoined.lean) supplies the two
native fermion activity bounds, the undivided integral with every tame
insertion, and propagation by the same linear kernels. The smooth and
sharp projected gauge laws have a joint subsequence. A positive-type
cutoff forces a strictly positive shift. Comparing the two nonlinear
flows and controlling local insertions uniformly remain open. See
[Matched.md](Matched.md) for the exact normalizations and hypotheses.

## Subsequences and translations of mixed fields

[WindowLimits](WindowLimits.md) gives common cutoff and period
subsequences from bounds on each fixed joint test. It separates these
iterated limits from the extra estimate used to select a single diagonal.
The translation argument uses the signed lattice shift at the original
seam and controls the remaining real displacement on ordered tests.

## Arbitrary orders and charge limits

[Separated columns](LocalBounds.md) gives the all-order estimate and its
transport through the Gold kernels. [Charge limits](ChargeLimits.md)
explains the compact word domain and the two iterated weak limits.

## Replay

For just the trace extension and the finite Wilson law, use the following
from the repository root. This keeps the original imports and checks all
public results of the ten modules, including the convolution and the
finite Berezin integral. It does not issue a paper receipt.

~~~sh
work="$(mktemp -d)"
note="$PWD/paper/notes/connected-cutoff"
sh formal/setup.sh "$work"
export ELAN_HOME="$work/elan" PATH="$work/elan/bin:$PATH"
(
  cd "$work/project"
  lake build YM.CF.Lattice.Overlap YM.CF.Lattice.Local YM.CF.Index.Mod4 YM.CF.Matter.Rep
  lake env python3 -I -B "$note/check.py" "$PWD" --gram-only --normal-imports
)
~~~

Use `--windows` in place of `--gram-only` to include the compactness,
diagonal selection and translation proofs with the same build prerequisites.

For the short mass prefixes, strip and strength bounds, tempered
extensions, local diagonal bounds, contact terms, charge limits and energy selection, run these two commands
in the assembled project with the same environment.

~~~sh
lake build YM.CF.Fock.CAR YM.CF.Fock.Glacier YM.CF.Fock.Pairs YM.CF.Fock.PfMinor YM.CF.Fock.Reap YM.CF.Fock.Salary YM.CF.Fock.Switchboard YM.CF.Fock.Volume YM.CF.Index.Mod4 YM.CF.Lattice.Local YM.CF.Lattice.Overlap YM.CF.Matter.Rep YM.CF.Mir.Border YM.CF.Operator.Basic YM.CF.Reflect.Cone YM.CF.Reflect.Paint YM.CF.Sedge.Craft
lake env python3 -I -B "$note/check.py" "$PWD" --finite --normal-imports
~~~

For the full comparison replay, start in the repository root with a fresh work directory outside this tree.

~~~sh
work="$(mktemp -d)"
note="$PWD/paper/notes/connected-cutoff"
sh formal/setup.sh "$work"
export ELAN_HOME="$work/elan" PATH="$work/elan/bin:$PATH"
cd "$work/project"
python3 -I -B "$note/mesh_imports.py" "$PWD" --apply
lake build YM.CF.Lattice.Overlap YM.CF.Lattice.Local YM.CF.Index.Mod4 YM.CF.Matter.Rep
lake build YM.Extra.WILSON_STARTUP.Design YM.CF.Reef.Pole YM.CF.Thera.Lawn
lake build YM.CF.Fock.Volume YM.CF.Fock.PfMinor
lake build YM.CF.Fock.Salary YM.CF.Sedge.Craft YM.CF.Sedge.Pause YM.CF.Lattice.Reference
lake build YM.CF.Spire.Elys YM.CF.Brace.Quartz YM.CF.Mir.Border
lake build YM.CF.Spire.City YM.CF.Tap.Gamin YM.CF.Skye.Snap YM.RG.Block
lake build YM.CF.Scree.Locus YM.CF.Skye.Pine YM.RG.Masks
lake build YM.CF.Taxi.Boot YM.CF.Rue.River YM.CF.Prism.Pecu YM.CF.Reef.Aqua YM.CF.Vale.Honor
lake build Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Fintype.Powerset Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
lake build Mathlib.Algebra.BigOperators.NatAntidiagonal Mathlib.Algebra.Polynomial.BigOperators Mathlib.Algebra.Polynomial.Degree.Lemmas
lake build Mathlib.Analysis.SpecialFunctions.Complex.Log
lake build Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension YM.RG.Push
lake build Mathlib.Topology.ContinuousMap.Compact Mathlib.Topology.ContinuousMap.SecondCountableSpace Mathlib.Topology.MetricSpace.ProperSpace
lake build Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Data.Fintype.Perm Mathlib.Order.WellFounded Mathlib.Analysis.Complex.Basic
lake build Mathlib.Data.Nat.Choose.Cast Mathlib.Algebra.Ring.Subring.Basic Mathlib.Data.List.OfFn Mathlib.Data.List.FinRange Mathlib.Tactic.Abel
lake build Mathlib.Algebra.Ring.Parity Mathlib.Topology.CompactOpen Mathlib.Topology.MetricSpace.Pseudo.Pi Mathlib.Data.Set.Finite.Range Mathlib.Tactic.Ring
lake build Mathlib.MeasureTheory.Integral.Bochner.Set Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
lake build Mathlib.MeasureTheory.Measure.SeparableMeasure Mathlib.Analysis.Normed.Module.WeakDual Mathlib.Topology.MetricSpace.Cauchy
lake build Mathlib.MeasureTheory.Function.ContinuousMapDense Mathlib.MeasureTheory.Measure.Prokhorov Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
lake build Mathlib.Analysis.MeanInequalities Mathlib.MeasureTheory.Integral.Prod Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
lake build YM.Extra.WILSON_STARTUP.Clock YM.Extra.WILSON_STARTUP.Ink YM.Extra.WILSON_STARTUP.Face YM.Extra.WILSON_STARTUP.Residual
lake build YM.Gauge.Size Mathlib.Analysis.Calculus.ContDiff.Deriv Mathlib.Analysis.Calculus.Deriv.MeanValue
lake build Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
lake build YM.CF.Continuum.Block YM.CF.Vale.Sail YM.CF.Vale.Archer YM.SectorNext.LARGE_FIELD_REMAINDERS.Delay
lake build YM.CF.Vale.Basil YM.CF.Girt.Bridge YM.CF.Girt.Quay YM.CF.Skye.Bent YM.Push.SECTOR_MEASURE.Decompose YM.CF.Vale.Spur
lake env python3 -I -B "$note/check.py" "$PWD"
python3 -I -B "$note/flat_spectrum.py"
python3 -I -B "$note/flat_gram.py"
~~~

The mesh replay above uses a separate scratch project.
[mesh_imports.py](mesh_imports.py) checks the complete original and
resulting digests for six files. It removes four umbrella Mathlib
imports, narrows a fifth and removes the unused namespace `Height`
from one `open` command in `Beam.Docket` on the import path of
`Continuum.Billhead`. No theorem body changes. A formal
receipt requires its own unmodified project from the corresponding
repository revision.

The spectrum check needs SymPy. The Lean replay uses the pins in
[upstream.json](../../../formal/upstream.json), rebuilds the relevant Paper
sources in a temporary directory and uses the plain compiler with
`--trust=0 -DautoImplicit=false`. To reduce memory, it replaces the umbrella
Mathlib imports with [mathlib.txt](mathlib.txt) and the module-specific imports
listed in [check.py](check.py). It preserves the definitions and proofs.
Pass --normal-imports to keep the original imports. The last Lean invocation
checks all listed names with #print axioms, allowing only propext,
Classical.choice and Quot.sound. This is a component replay. The
project-wide score uses [receipt.py](../../../formal/receipt.py) separately.
