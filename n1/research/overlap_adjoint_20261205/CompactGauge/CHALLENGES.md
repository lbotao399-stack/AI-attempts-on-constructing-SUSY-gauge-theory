# Audit of the first compact-group submissions

The [earlier review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076#issuecomment-8301167913)
concerns d516fd22b and came from Google Gemini. It challenges
three mass, five integration and four current claims.
The 12 leaves carry exactly 16.96 points by gates.tsv. Removing
them alone from that submission leaves 35.30. Removing their
dependents is mandatory. At 5e27b9a6 there were 63 approvals
worth 57.10. Suspending these 12 with their full dependent set
leaves 10 approvals worth 13. The approval here is always
the author's. The earlier comment has no binding or scoring
power over a revised proof. Each final row retains the requested
status 缺乏交叉检验.

For the archival SU(3) comparison, the two-kernel left-derivative
test in [block.md](proofs/block.md) independently gives $-2$
against the printed $+2$ in the original submission. Its
subsequent correction in [PR 3081](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081)
does not transfer any points. The common-frame and infrared
issues identified in the [construction audit](../../../milestones/CONSTRUCTION_SCOPE_CURRENT.md)
must be checked separately. Use the corrected compact-group
branch for the calculations here.

## Questions to resolve before restoring any affected credit

* C08 requires an explicit empty-ratio estimate and a common
  trajectory covering moving rows.
* C07, C11, C12 and C15 require a precise account of the two
  compact widths, the fixed cap, rough fields, the zero-dimensional
  case and the step actually iterated.
* E01 and E04 require separate order-two, central and mixed tests
  and checks of the nonzero derivative at a zero coefficient.
* E03 and E05 require bounds with the actual fast center coupling
  before and after averaging, including correlated flux weights.
* B08 requires a calibration tied to physical breaking and the
  induced local mass, including the index-two coefficients.
  The small-box and full-sum issues are different.


## Fixed revisions and arithmetic

[PR 3082](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4744571ca3b0aa1730402eed9b482d6ea2d6a9a4/n1/research/overlap_adjoint_20261205/CompactGauge/INDEPENDENT_CROSS_AUDIT.md)
examined 5e27b9a6. Its 21 disputed weights sum to 21.40.
Its remaining 35.70 counts some consumers of disputed inputs.
For example C11 is disputed but its consumer D01.1 was counted.
Use the transitive prerequisite check here instead. No score
in that review carries to a new proof.

In [the SU(3) review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/reviews/A01.md)
at 7f715f68 the proposed bare weight at the identity for
$\beta=0$ is one. [The actual proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/finite.md)
gives a convolution of squared bumps, hence a value at most
$e^{-2}$. The same review's [mass description](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/reviews/B08.1.md)
includes a separation of one third the period, whereas
[calibration §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/calibration.md) imposes
$\rho\le\ell/4$. The recorded 103/103 was reproducible by
the checker including the 427 repository files and all 72
Python files under checks. Those two mismatches alone rule
out treating it as a verification of these calculations.
They do not disprove either construction. The [octet
assessment](SU3.md) starts at zero, uses $r=1/240$, and
rechecks the extra migration clauses separately.

## Repairs

* [C08](proofs/regulator.md) now pays for a product of link balls
  and all moving rows before the choice of mass.
* [E01](proofs/channels.md) includes the order-two, neutral and
  mixed ranks. [E04](proofs/ward.md) gives the ordered derivatives
  with explicit signs, reproduced by
  [minor recursion](checks/derivative.py).
* E03 and E05 use [the actual conditional central law](proofs/toral.md)
  and [the folded count](proofs/count.md). The subtraction is
  made before gauge averaging. The fast-coupling estimate is
  a weighted pointwise and normalized total variation estimate,
  including the correlated class probabilities. The bare unweighted
  supremum on exceptional central fields is not used.
* The compact chart [now used](proofs/exterior.md) includes
  $1/240$ for SU(3) and the exact finite-group formula.
  The extra width-nine lift term is canceled, not imposed on
  the physical measure. The [subset center](proofs/reserve.md)
  uses the same Gaussian determinant for all coarse flags.
  It gives a [local rough estimate](proofs/compact.md) and a
  [two-copy numerator](proofs/quartic.md) even at a zero
  of the output. A fixed physical displacement has exponential
  suppression where claimed. The separate unconditioned
  history estimate charges all later exterior observations.
  The first output and its second integral have the
  [same conditional data](proofs/reentry.md). This is
  separate from an induction to arbitrary depth.
* The [separated mass condition](proofs/separated.md) now uses
  the clover at both ends, the dynamical force, all defect
  terms and both physical distances. Its denominator includes
  the full saturated wedge on index-two sheets. A positive
  signed time transform, two displaced links and a smooth
  gauge multiplier give an explicit lower bound **after**
  full gauge averaging. The [second determination](proofs/mass.md)
  has denominator row $D-P$, not $D_m-P$. Its $1/144$ margin
  is used only with all axes of length at least four. At length
  two the $O(2)$ example really has a zero sector denominator.
  The full sum has a separate link-ball bound. The stated
  $SU(3)$ involution fixes four adjoint directions and gives
  normalized squared hopping norm two. See the
  [exact tests](checks/separated.py).
* C16 uses the [integer chains, actual cyclic words and repair
  proof](proofs/frame.md) on the full period lattice. The
  [two Gram gaps](proofs/history.md) apply to the same fine
  argument, with the incoming projection kept separate.
  The [integrated estimates](proofs/step.md) include the color
  sums on every slot and forbid repeated payment for a flag.
  These three files no longer require an unmerged lemma for those
  estimates. The [charged response](proofs/refit.md) includes the
  full mixed source, the fourth exterior degree and the two kinetic
  constraints. Its use of the local analytic contracts is listed
  separately in history. See [the mixed-source check](checks/charged.py).
* C17 on our **centered** route has an extra obstruction.
  The zero digit is a rooted loop. Its character can vary on
  support, while rotation at the root preserves that character.
  The [short network](proofs/network.md) and the [polynomial
  comparison](proofs/graph.md) keep one draw for all repeated
  uses. This obstruction concerns transporting the direct-path
  proof to our changed route. The [layer estimate](proofs/incident.md)
  uses the operator norm on exceptional endpoint pairs for
  concentrated profiles. The [joint test](proofs/continuation.md)
  for a group with center uses an exact independent expansion
  of the position sums and a conditional Gaussian two-norm on
  that same expansion. See [pairs](checks/pairs.py) and
  [networks](checks/network.py). The fixed-period exponential
  remains present in C17.
* C14.2 and C18 require the compact radius after division.
  At the [two cuts](proofs/cut.md) a temporal diagram or
  permutation changes the exit operator. The squared norm
  erases that direction, so the [tile bound](proofs/radius.md)
  allows the extra spatial restrictions at each stage.
  The [separate scalars](proofs/comparison.md) include the
  field-dependent heat trace. The [common divisor](proofs/normalized.md)
  includes the count and central covolume, all raw and
  saturated coefficients, and the joint noise at every
  measured width. On the untwisted octet the first possible
  singular term with only plus rows needs six, while
  corrected sectors can need two. See the exact
  [cut](checks/cut.py) and [saturation](checks/saturation.py)
  examples.
* The [two measured halves](proofs/isolation.md) cannot
  be declared independent just because the graph factor
  has detached from the marked history. A centered short
  loop still appears in that factor. The scalar comparison
  stops first at $H_v\ge a^{-1/5}$ and uses reference
  **physical vacuum** samples in randomly translated boxes.
  The discarded boundary probability costs $C(1+k_0)a^{1/20}$.
  The [positive sum](proofs/reflection.md) then keeps the
  original toral gauges while projecting the full temporal
  centralizer on the surviving components. See the
  [nonsplit test](checks/reflection.py). The [common
  polynomial](proofs/compatible.md) identifies the
  signed mass zero and the exact charge action even
  when the folded sum has less axial symmetry than
  a local correction-free chart.
* In [the physical-resolution limit](proofs/resolution.md)
  the equal-corner connector of two unequal centered widths
  need not be one. Its normalized adjoint trace multiplies
  the fourth power of the width ratio. With a nontrivial
  component action on the center the [shared root](proofs/central_graph.md)
  retains the covariance of the two finite rotations.
  The central graph estimate is in variation against its
  varying Gaussian comparison. On the original link variables
  a flat limit for all Borel tests is impossible even for a
  single torus square. See [the exact examples](checks/resolution.py).
* The energy test uses [a periodic chart](proofs/periodic.md)
  with a principal three-generator background. An identity
  background would have the periodic spin kernel, and a
  nontrivial magnetic period is unavailable for some simple
  groups. [The radius estimate](proofs/all_scales.md) crosses
  all neighboring spacings. [The trace response](proofs/trace.md)
  retains the mass sum even at axial order four, with a
  separate bound on a possible charged entry in the raw
  unprojected equations. [The pressure difference](proofs/selection.md)
  measures the energy on the full component sum, using
  [the limiting sign](proofs/balance.md) on each orbit.
  See the [spin spectra](checks/periodic.py) and
  [reflection and charge tests](checks/balance.py).
