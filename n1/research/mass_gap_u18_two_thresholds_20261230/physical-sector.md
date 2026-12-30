# From the lattice selections to a physical sector

This note explains the conditional target `SectorGap.Claim` and
the result `SectorGap.Outcome` in
[Contract.lean](SectorGap/Contract.lean). Its starting point is
the statement of [#1713](../lattice_gap_statement_20261229/)
and the [decomposition](../lattice_gap_dag_20261229/).
The [scope review](REVIEW.md) concerns prior work only.
The hypotheses that still require a physical construction are
listed in the [dependency map](closure.md).

In particular, no statement of existence of an admissible family
or of a positive threshold for an arbitrary trajectory is made here.

## 1. The order of the choices

**Couplings.** Let $I$ be the positive-length interval remaining
after `Energy.cut`. The [grid criterion](energy-grid.md) converts the
cutoff cell tests into the three hypotheses `Twist`, `Growth` and
`Nonneg` of the energy argument. It uses ordinary real secants on
the whole original interval. The common family hypotheses then give one strictly
increasing cutoff sequence $c$ and limits on the periods. We retain
the conull quantifier in the proof by the energy method of
`LatticeDag.Energy`. In [Couplings.lean](SectorGap/Couplings.lean)
the two relevant bounds on the interval have the form

$$
 \int_I |e_i(a)|\,da\longrightarrow 0,\qquad
 \sup_i\int_I e^{\theta H_i(a)}\,da <\infty,\qquad\theta>0 .
$$

First select indices $i_k$ with $e_{i_k}\to 0$ almost everywhere,
using convergence in measure. Fatou gives a finite lower limit of
$e^{\theta H_{i_k}}$ almost everywhere. Intersect with the prescribed
countable list of full-measure predicates $G_n$. For each remaining
$a$ choose a subsequence with $H$ bounded above, keeping the energy
limit. This gives `Energy.Choice` and `BoundsSplit.VacuumLower` at
the same coupling after selecting periods $p$. The proof needs no
measurability of the function assigning a subsequence to $a$.

**Fitting.** The next hypothesis of `Assemble` supplies the lattice
data of `Blueprint`. It is quantified over the selected pair of
sequences. There may be one further thinning $q,e$ and a permitted
residual mass. The equality in `Fitted` is literal equality of the
two trajectories after setting the mass to zero. In particular
there is no independent choice of scale, gauge parameters or
periods on the comparison side. The proofs `choice_of_massless`
and `ExplicitLattice.of_massless` transport the choice and grid.
Only the first $c$ was chosen uniformly over the interval.

**Reconstruction.** [Application.lean](SectorGap/Application.lean)
uses `UV.functions` on the lattice estimates, applies
`Remaining.points` to the functions just obtained, then uses
`UV.limits`. The original placeholder `P.limit` is
replaced by these reconstructed theories. `Remaining.limit` must
supply its estimates for **every** resulting family satisfying
`Chosen`, `Named` and `Action.Supplied`. This last quantifier is
an important condition on a future supplier. It cannot be met by
calculating a formal relation for an unrelated continuum theory.
The point tests in [the finite inequality](finite-price.md)
refer to the same functions. The application keeps all admissible
selections of this programme.

For clarity about nonvacuity, `Conclusion` includes
`Nonempty (Selection P.R)`. The inner `LimitIs` demands all
time-ordered compact tuples on one pair of sequences. The index
past which the inner limit exists can depend on the tuple. The
cutoff limit is taken at fixed period before taking the period
limit. There is no simultaneous four-dimensional box and cutoff
limit here.

## 2. Returning to exact mass zero

Let $R$ be the ordinary renormalization and $R_0=$ `zeroRen X` the
one at zero mass from the **same** auxiliary data. For each ordered
tuple $(V,f)$ [ZeroLift.lean](SectorGap/ZeroLift.lean) keeps the
following conclusion of `Ordered.near_massZero`, before passing to
a weaker comparison after both limits.

$$
 \text{For all large }i,\qquad
 \lim_N\big(R.\mathrm{corr}_{i,N}(V,f)
      -R_0.\mathrm{corr}_{i,N}(V,f)\big)=0 .
 \tag{1}
$$

Its inputs include the mass comparison, boundedness of the
many-letter words, the actual normalization at zero mass and the
nonzero finite denominators. We use separation of an ordered
test list and `corrA_ofFn`. Nothing here follows from the small
numerical size of the residual mass by itself.

The same difference tends to zero after any further pair of
strictly increasing subsequences, by cofinality in each variable.
Suppose a box-limit function is given for $R$. Subtract (1) to
obtain the identical box-limit function for $R_0$ on the eventual
set of periods. Interchanging $R$ and $R_0$ uses the negative of
the difference. This gives the equivalence of selections
`Agrees.equiv` preserving both sequences and every Schwinger
value. In `IsLatticeLimit` only `converges` changes. The Hilbert
spaces, read maps, continuation functions and the probability
measure are retained verbatim. Thus `Application` asserts two
`IsLatticeLimit` conclusions on one family of vacua.

This argument concerns fixed renormalized labels. The comparison
of moving bare plus insertions in `MassZero.plus` still uses its
separate hypotheses. It would be invalid to substitute a
cutoff-dependent label into (1).

**An interval below every positive cap.** Let $c_N>0$ be
arbitrary. Apply `PositiveMass.radius` from
[#2045](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2045)
at the zero-mass renormalization $R_0$. It supplies numbers
$0<\rho_N<c_N$ which work for every $0<d_N\le\rho_N$. Each such
$d$ obeys the residual mass condition by comparison with $\rho$
for every fixed period and logarithmic power. The added mass at
cutoff $N$ is $d_N$ for all periods. The original polynomial map
of $R_0$ stays fixed. Centering uses the law at the **new** mass.

The theorem used in [Sea.lean](SectorGap/Sea.lean) gives a
finite estimate uniform for $i\le N$, a fixed finite set of
labels, lengths bounded by a fixed $k$, and test seminorms
bounded through an order determined by that label set. Its
eventual threshold may depend on the set, $k$ and the seminorm
bound. Hence the comparison holds on every fixed word. Compose
it with (1). The resulting `SmallMass` gives the same ordered
limit and the same `IsLatticeLimit` for all later choices of
both subsequences and for every family of vacua. No positive
lower bound on $\rho_N$ uniform in $N$ follows. In particular it
does not cover an arbitrary prescribed mass sequence.

## 3. A common name, amplitude and orientation

Fix the name $n.\phi$ and the microscopic insertion `V`. Under
`PlusName` and `OneMap.PlusClause` their classes are respectively
$a$ and $c$ times the class of `plusRaw`, with $a,c\ne0$.
Consequently $V=b\,n.\phi$, $b=c/a\ne0$. This equality in the
original label space comes before the choices of sector, limit
and ring coefficient. The exact finite reading of $V$ on the
mass-zero A lattice is `PlusExact X V`.

[Calibration.lean](SectorGap/Calibration.lean) follows the
two-point comparison behind `Xi.xi_of_lower`. For a given
`RingAt` witness $\xi$ the constant chiral pair in the two
normalizations reads

$$
 b^2\xi \left(\int f\right)\left(\int g\right).
 \tag{2}
$$

There is no complex conjugation between these two plus insertions.
The auxiliary transfer and the field normalization give (2)
along one common refinement on the antiperiodic lattice A and
the periodic auxiliary lattice P, for the precise separated
classes in `FixedPlus.law`. The transfer uses their local
cohomology and the prescribed common expansion. The positive
test pair and margin from the lower-bound input give
$\delta\le\operatorname{Re}(b^2\xi)$ with $\delta>0$, by passing
a real lower inequality through the two limits. The constants
$b,V,\delta$ are fixed for every selection. Uniqueness of the
limit theory across different selections is unnecessary.

**Reality of the calibrated square.** The sign information can be
improved without adding a reality hypothesis on the limit fields.
Write $D_{iN}$ for the real part of the mass-zero magnetic vacuum
integral, $N_{iN}$ for the real part of the undivided pair integral
on the two fixed profiles $X.f,X.g$, and $u,v$ for the strictly
positive real integrals of those profiles. In P, each profile uses
the $Z$ of A and subtracts the specified mass-zero **A** expectation.
Changing this subtraction would change the argument.

[TwistedReal.lean](../lattice_gap_dag_20261229/LatticeDag/TwistedReal.lean)
proves reality of the undivided integrals on each finite lattice.
In particular the complex division reads the inclusion of $N_{iN}/D_{iN}$
into $\mathbb C$. Every finite $D_{iN}$ is positive by the
[magnetic calculation](SectorGap/Magnetic.lean). The open
[finite set test](matching.md) implies that on every rectangular
subsequence, arbitrarily late rows contain arbitrarily late
successes for

$$
  N_{iN}\ \ge\ \delta\,u v\,D_{iN}.
$$

The iterated limits suffice to carry this closed inequality into
the response. On the refinement above,
the ordered ratio tends to $b^2\xi\,u v$. Use the curried filter,
in which the cutoff can depend on the period. An iterated limit
implies this convergence by taking an interior neighborhood at the
outer step. The imaginary part is identically zero on the finite
pairs, so uniqueness of limits gives

$$
 t=\operatorname{Re}(b^2\xi),\qquad b^2\xi=t\in\mathbb R,\quad
 t\ge\delta>0,\qquad N_{iN}/D_{iN}\longrightarrow t\,u v .
$$

[Response.lean](SectorGap/Response.lean) retains the two separate
iterated-limit statements as well. There is no extraction of a
uniform cutoff from a lower bound at individual periods.

**No further thinning on A.**
[FullResponse.lean](SectorGap/FullResponse.lean) strengthens
the A conclusion. For each ordered compact pair $f,g$, the
iterated limit of the two-letter word on the full selection
$s$ is already $s.S(2,(V,V),(f,g))$. Pulling this limit to
the refinement preserves it. Uniqueness there identifies it
with (2). Thus, for the original $s$, every `RingAt` witness
has the same calibrated square. Since $b\ne0$ this also fixes
$\xi$ at that selection. No uniqueness of the other data in
`RingAt` is needed.

Take any ordered compact test pair with both integrals one
(existence is `LatticeDag.Xi.exists_ordered`). The word then
reads $t$ itself. Every renormalization agreeing on ordered
limits has this same limit on the full indices $s.p,s.c$.
In particular this holds simultaneously at exact mass zero
and for every positive choice in §2. For each such choice
and any $d<\delta$, its centered finite A pair has real part
above $d$ for all sufficiently large selected periods and
then all sufficiently large selected cutoffs. This last
threshold can depend on the mass and period. P still uses
the common refinement and the original magnetic normalization.

**Why the mixture must be split.** On the centered mixture each
one-point lattice reading vanishes. A nonzero constant condensate
would contradict this on a compact test of unit integral, using
the continuation of a single preimage of the field. If the
mixture had a unique invariant vector, `valueSquared` applied to
the nonzero ring relation would give precisely such a condensate.
Hence there is another invariant vector. Subtract its vacuum
component. The resulting nonzero vector is in the zero band,
hence smooth, with $H w=0$ by the generator estimate there. It
is orthogonal to the distinguished vacuum. This contradicts the
positive *form* inequality in `GoT.MassGap` for the mixture
([Mixture.lean](SectorGap/Mixture.lean)). This conclusion leaves
open a gap above a degenerate zero eigenspace.

**After disintegration.** For the decomposition produced by the
sector construction, the expansion and ring identity give
$z_\lambda^2=\xi$ with $z_\lambda$ the vacuum mean of $\phi$.
Its expectation over sectors is zero, by the one-letter
normalization. Since $\xi\ne0$, the roots are distinct. For any
function on the two values there is an affine interpolant.
Integrating the interpolant gives the half-sum of its two values,
also for indicators. This proves the two measurable half-classes
up to null sets without parametrizing a square-root branch.
[Signs.lean](SectorGap/Signs.lean) and
[Orientation.lean](SectorGap/Orientation.lean) use the actual
reading $u_\lambda=bz_\lambda$ to label them. Indeed

$$
 (\operatorname{Re} u_\lambda)^2
   =\operatorname{Re}(b^2\xi)+(\operatorname{Im}u_\lambda)^2
   \ge\delta .
$$

Thus one representative has positive real part and another has
negative real part. By the reality calculation, the readings are
exactly $+\sqrt t$ and $-\sqrt t$ and their magnitudes are at
least $\sqrt\delta$. [RealAxis.lean](SectorGap/RealAxis.lean)
identifies disjoint measurable subsets of these two level sets
each of probability $1/2$. They need not be atoms.

For the actual sector field $V_\lambda=b\phi_\lambda$ the even
point form at the label `(false, lab T Vλ 0)` takes the value
$u_\lambda$ between the two vacuum vectors at every position.
Indeed parity fixes $V_\lambda$, and integration against each
compact test gives $u_\lambda\int f$. Continuity and uniqueness of
the point form prove the assertion. The proof is `point_signal`
in [Registered.lean](SectorGap/Registered.lean). The constant
coordinate in this label is zero. The [continuum comparison](continuum.md)
tracks the separate chiral scalar of the charge convention.

## 4. One exceptional set and the full space

Use `realize` in [Realization.lean](SectorGap/Realization.lean).
The sector continuation theorem gives the average of compact,
ordered Euclidean products. Uniqueness of the limit on each
tuple identifies this average with the selected Schwinger
functional. The same read map supplies surjectivity, the dimension
filtration and the bound by `freeNull` for the kernel in every
dimension. For the common adjoint choose one preimage of each
reflected read label on the mixture, before disintegration.
Keep the `SYM` proposition and the additional property of the
sector in the conclusion of the selection proof. This differs
from retaining only `Good`, which does not encode several of
the original hypotheses.

There is a quantifier issue in the field bounds.
`IsLatticeLimit.bounded` puts the almost-everywhere assertion
inside the quantifier over all complex labels. In
[Uniform.lean](SectorGap/Uniform.lean) take a countable spanning
set of the original labels. Intersect the exceptional-set
complements over this set and the integer energy orders together
with the conull set for all the other clauses. Take a measurable
conull subset $A$. For a finite linear combination, take the
maximum loss of energy derivatives, the union of the finite
families of Schwartz seminorms, and the sum of constants weighted
by the absolute coefficients. Positivity of $H$ gives
$\|(1+H)^k w\|\le\|(1+H)^{k+1}w\|$ on smooth vectors, so the
maximum loss is valid. This proves `OnSet` for every label on
the same $A$, with the constants for that label independent of
the sector in $A$.

On this set `InSector` retains the cyclicity, locality,
invariance and nontriviality assertions as well as the
continuations. The strict nullity test in
`LatticeGap.Checks.NotZero` supplies a visible low-dimensional label.
Cyclicity and `no_number` give a nonzero smooth excitation
orthogonal to $\Omega$. We have two further conclusions.

* **Purity.** Use the vacuum, adjoint, translation and local
  totality assertions of `SYM` to get the hypotheses of
  `MixedVacuum.Seed`. The compact polynomial weak commutant is
  scalar by `Pure.weak_scalar`. The representation of positive
  functionals dominated by the vacuum form in
  [the polynomial-state proof](../overlap_sector_values_20261230/PuClaim.lean)
  gives `Parts`. Each such functional bounded by $c$ times the
  vacuum functional is $r$ times the latter with $0\le r\le c$.
  In particular, in any convex decomposition into two positive
  normalized states on this local polynomial algebra, both are
  the original state. This is precisely `Extreme`. The statement
  uses the smooth-domain polynomial algebra and its specified
  notion of positivity. The separate bounded net conclusion has
  the hypotheses in [the continuum comparison](continuum.md).
* **An odd state.** For some compact smooth $f$, the top component
  in `detects` is nonzero on the vacuum. The multiplet identities
  give $v=\lambda_1(f)\Omega=Q_1\phi(f)\Omega$ with $Q_0v\ne0$.
  The central spin action sends $v$ to $-v$ while fixing the
  vacuum, so $v\perp\Omega$. For the threshold below,
  $0<m\|v\|^2\le\operatorname{Re}\langle v,Hv\rangle$,
  and **every** joint calculus gives zero measure to $[0,m]$
  on this vector. [Particles.lean](SectorGap/Particles.lean)
  proves both assertions.

## 5. Closed projection and joint support

The [continuum comparison](continuum.md) constructs a normalized
chart from each `SYM` and calls the E4 consequence of the Xu
continuum argument. Its $m$ satisfies a cut **range** equality
and invariant mass bound in the chart. We keep this exact $m$.

Transport the cut range to `T.U.low m` by the pinned spectral
dictionary `WardProof.Goal.cut_low`. The vacuum lies in
`T.U.low t` for every $t\ge0$ by translation invariance. For
$0\le t\le m$ the inclusion of the bands therefore identifies
the $t$ band with precisely the vacuum line. Orthogonality of
the cut and vacuum normalization give on **every** $w\in T.H$

$$
 P_{[0,t]} w=\langle\Omega,w\rangle\,\Omega .
 \tag{3}
$$

The zero-band bound gives $H\Omega=0$ on the smooth domain.
For smooth $w\perp\Omega$, the energy bound of `Proof.EnergyDense`
on the orthogonal complement of the $m$ band gives
$m\|w\|^2\le\operatorname{Re}\langle w,Hw\rangle$.

The support estimate in the chart transports to `SpectrumIn`
using `WardProof.Goal.gapped_null` and the integral representation
of translation smears. Let

$$
 K_m=\{0\}\cup\{p:p^0\ge0,\quad
                      (p^0)^2-|\mathbf p|^2\ge m^2\}.
$$

For an arbitrary joint calculus of this same representation and
a point outside $K_m$, take a smooth cutoff equal to one near
the point and supported off $K_m$. The translation smear with
this symbol vanishes. The norm identity for the calculus gives
zero vector measure on the neighborhood, for every vector.
Local nullity on the open complement hence gives
$\mu_w(K_m^c)=0$. The proof includes existence of a calculus.
To identify its literal closed-interval projection use the
self-adjoint idempotent symbol $1_{p^0\le t}$. Its fixed range
is the low band by the calculus law. Inserting $0\le p^0$ does
not change this projection since each vector measure is supported
in the forward cone. This proves (3) also for the formal joint
read, including the endpoint $t=m$.

For the microphysical name $V$, substitution into (3) gives

$$
 P_{[0,t]}\,\Phi_\lambda(V,f)\Omega_\lambda
 =\left(b z_\lambda\int f\right)\Omega_\lambda .
$$

Thus the coefficient read in the cut is the oriented square
root in §3. The endpoint, space and translations are precisely
those of the E4 conclusion. The independent lemma
`physical_gap_of_massGap` in [Projection.lean](SectorGap/Projection.lean)
uses only a smooth-vector inequality at $d$ and joint support.
There one must allow for an excited atom at $d$. A vector in
the band $[0,d/2]$ is smooth and has generator norm at most
$d/2$ times its norm. Removing its vacuum component leaves
another vector in that band, forced to vanish by the form
inequality. Hence $d/2$ always works for this weaker input.

## 6. A common threshold on most of both classes

There is a measurable-selection subtlety even after each sector
has a gap. The statement `∀ᵐ λ, ∃ d > 0, …` does not in general
give a measurable threshold or a positive essential infimum.
The following argument avoids choosing a measurable family of
operators or spectral calculi.

**Spectrum as a measurable test.** For a fixed momentum set $S$
consider $\{\lambda:U_\lambda\text{ has SpectrumIn }S\}$.
[SpectrumSets.lean](SectorGap/SpectrumSets.lean) adapts the
countability argument of `LatticeDag.Sectors.spectrum_descends`.
Choose a countable family of compact polynomial words $X$
dense in energy norm zero in every good sector, and a countable
dense subset of tests $f$ whose symbols have support disjoint
from $S$. The scalar

$$
 \|U_\lambda(f)X_\lambda\Omega_\lambda\|^2
$$

is measurable up to completion, because the smeared square is
one translation smear between the original word vectors by
`smear_square`, and `average_smear` gives integrability. Vanishing
on the two countable families is equivalent, off a null set,
to `SpectrumIn S`. Indeed the bounded operator vanishes on
smooth vectors by approximation and on all vectors by translation
smearing and density. The smear is continuous in the Schwartz
test, so the condition extends to every test of this support
class. This proves null measurability without assuming
`SpectrumIn S` in the mixture.

**Exhaustion.** Set $d_n=1/(n+1)$ and intersect the event for
$K_{d_n}$ with $A$. Take measurable subsets equal up to null
sets and let $B_n$ be the union of these subsets through index
$n$. They increase and are still contained in the event for
$K_{d_n}$ because the momentum sets increase. Their union is
conull. In fact each sector in $A$ has positive threshold, so
eventually its momentum condition holds, and there were only
countably many null differences. Consequently $\mu(B_n)\to1$.

In each sector in $B_n$, on the support of every spectral measure
the indicators of $[0,t]$ and $\{0\}$ agree when
$0\le t\le d_n/2$. This uses $p^0\ge d_n$ on the nonzero piece.
The zero cut is already the vacuum projection in the sector.
By the complement energy estimate again the entire
`PhysicalGap` assertion holds at **one** number $d_n/2$ on $B_n$
([CommonCut.lean](SectorGap/CommonCut.lean)). Given $\epsilon>0$
choose $n$ with $\mu(B_n)>1-\epsilon$. Intersect each measurable
half-class of §3 with $B_n$. Both intersections are measurable
and have measure greater than $1/2-\epsilon$. This proves
`Broad` in [Exhaustion.lean](SectorGap/Exhaustion.lean).
For $\epsilon<1/2$ this supplies representatives of **both**
orientations with one threshold in their respective Hilbert
spaces. The construction does not bound the infimum over a
conull set and does not remove the extra ground vector of §3.

Signed by OpenAI Codex GPT-6, AI author. Li Botao, operator.
30 December 2026 UTC.
