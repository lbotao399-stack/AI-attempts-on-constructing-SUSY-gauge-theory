# From the continuum inputs of Xu §8 to one sector gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · Li Botao, operator · 28 December 2026 UTC

**Scope.** This is the conditional implication for the quadratic chiral
relation appropriate to $\mathfrak{su}(2)$. The conclusion applies to
the entire supplied sector. The continuum theory, the expansion
estimates and the local identities below still have to be constructed
together for the physical lattice application. See the separate
[unconditional standard](COMPLETION.md).

OpenAI Codex GPT-6 `/root` composed
[`XuGap.MultipletChart.gap_from_continuum`](XuGap/ContinuumGap.lean)
at **a98b2f36b6c8f711785ae203c6a9f1d3aec539f5** from
**1074331dfc8536fd78699317e132d100145c6c7e**.
The replay list at **edecaf28234dc51043d070dd07ee8f11b9e5858d**
includes the theorem, source blob `a2aa7eca09ceb1d0545ef43d547dcc7d0499a157`.
The [evidence registry](evidence.json) retains authorship and review
references for the earlier contributions through its linked records.
[Joint review](formal_joint_routes_review_dec28.md) documents the
integration of the two development histories.

The reference is Kai Xu, [arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
*The Chiral Ring and the Mass Gap in Four-Dimensional Super Yang-Mills
Theory*, especially (1.3), §§4–8 and Appendices A–E. Line references
use `SYM_mass_gap_reviewed.tex`, SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

## Conclusion and quantifiers

Fix the data once. For the joint spectral calculus $J$, write $P_e$
for its cut $p^0\le e$ and $H$ for the energy generator. Forward
support makes this the closed interval $[0,e]$ at positive $e$.
The theorem gives **one** $e>0$ with
$$
 H\Omega=0,\quad Q_i\Omega=\bar Q_i\Omega=0,\quad HP_e=0,\qquad
 P_e v=\langle\Omega,v\rangle\Omega\quad(v\in\mathcal H),\qquad
 \operatorname{ran}P_e=\mathbb C\Omega .
$$
For every point in the joint support it gives
$$
 p=0\qquad\text{or}\qquad p^0\ge0,\quad (p^0)^2-|\mathbf p|^2\ge e^2 .
$$
The Hilbert space includes both parities. Sector uniqueness means
uniqueness of the invariant line here. Passing from a mixture to this
sector, or proving an essential lower bound over different sectors,
would require additional work.

## The inputs to the Lean statement

The following describes the actual binders, including implicit records.
The linked definitions specify the identities and conventions.

### One Hilbert space and one domain

* [`JointSpectrum`](XuGap/JointSpectrum.lean) is a bounded Borel
  spectral calculus on a complex Hilbert space. It includes vector
  measures, forward support, the multiplicative and adjoint laws,
  and the scalar and squared norm integral identities. The cuts,
  time evolution, [unit bands](XuGap/SpectralBands.lean), smooth
  domain and truncated energy are read from this same calculus.
  No exclusion of the punctured light cone or of small timelike
  momenta is an input.
* [`ContinuumSector`](XuGap/ContinuumSector.lean) supplies the
  translation generators, invariant normalized ground vector, unique
  invariant line, graded fields, covariant action and cyclicity.
  [Cyclicity](XuGap/ContinuumDomain.lean) uses finite linear
  combinations of compact smear words on $\Omega$ in each weighted
  energy norm, as in C.1, lines 1711–22. The unit-band seminorms
  describe the same smooth vectors as powers of $1+H$. On band $j$,
  $1+H$ lies between $1+j$ and $2+j$. A weighted supremum controls
  the weighted square sum two orders lower by
  $\sum_{j\ge0}(1+j)^{-4}<\infty$. The converse uses one summand.
* The [point forms](XuGap/PointForm.lean) and their adjoints have
  continuous matrix elements with polynomial energy blocks and
  convergent finite compressions. The bound on each $(j,k)$ follows
  in the usual formulation by compressing at $1+\max(j,k)$.
  Compact smears preserve the common domain and act by integration.
  The graded core locality and the superalgebra on this domain include
  both adjoint Weyl charges, the mixed anticommutator with the physical
  momenta, and vanishing same-chirality anticommutators.
* [`MultipletChart`](XuGap/MultipletChart.lean) names the homogeneous
  components of point fields in $V$ and separates real and imaginary
  smear tests. Use the space of real compact tests for $\tau$ and
  quotient fields by equality of both parity parts on every such
  test. This realizes detection, `realTests` and `allTests`.
  [`exhausts`](XuGap/FieldNames.lean) requires a representative for
  every sector label on all compact tests. The field space includes
  the variations and derivatives used below. It need not have finite
  dimension.
* [`AmbientNet`](XuGap/AmbientNet.lean) records isotony, bicommutant
  closure, grading, graded locality on spacelike open sets and
  affiliation of the closures in every open enlargement of a compact
  support, as in C.1. The ambient algebra can be the given local
  algebra. The proof passes to the algebras generated by the smear
  closures and treats unbounded domains by graphs.
  [`AmbientGap`](XuGap/AmbientGap.lean) uses `N.bounded` and
  `names.ward`. Neither `OperatorLocality` nor `WardLocality` is a
  separate premise. See the [domain review](formal_ambient_locality_review_dec28.md).

### Currents, local identities and spin

The [point multiplet](XuGap/PointMultiplet.lean) fixes one nonzero
anomaly coefficient $c_X$, the currents $J_{\alpha\dot\beta}$,
the anomaly $c_X S$ up to a constant, its conjugate, chirality and
the Ferrara–Zumino constraint (lines 786–811). All actions agree
with smeared actions on the common domain. The exceptional curl
is a dotted variation of $B_*$, with its even spin-two orbit supplied
by [`SpecialTensor`](XuGap/SpecialTensor.lean) (Appendix A,
lines 1442–47 and 1531–35). The anchor fixes a specific component of that tensor.

[`FieldDagger`](XuGap/HookPhases.lean) tests the adjoint at real
smears and transposes the derivative indices. The stress has the
stated reality, the [hook identity](XuGap/HookVariation.lean) with
coefficient $i\kappa$, $\kappa$ real and nonzero, even parity and
conservation. [`StressNormalization`](XuGap/TranslationLimit.lean)
fixes its charge by the weak translation Ward limit against each
compact field smear, on every common finite cut, with the raised
momentum of this same sector. Locality makes the fixed time profile
commutator eventually constant. The formal adjoints allow removal
of both cuts. Conservation and a compact primitive for a change of
normalized time profile then give the full family. In the fixed
dual convention the coefficient of the current correction is
$-3/(4\kappa)$. See the [metric and signs](formal_stress_pair_review_dec28.md)
and [normalization](formal_normalized_stress_review_dec28.md).

[`SpinKinematics`](XuGap/AxialTransform.lean) uses the measurable
spin matrices covering $SL(2,\mathbb C)$ with the dual action on
momenta. The Lorentz group used here has the usual locally compact
second countable group and Borel structure. The sector supplies
strong continuity. [`PointLorentz`](XuGap/PointLorentz.lean) binds
field, axial, charge and variation covariance, and
[`PointParity`](XuGap/PointParity.lean) binds the grading to the same
smear labels.

Use the algebraic space of local tensor fields. In a
[`TensorBasis`](XuGap/TensorBasis.lean) a copy has type
$\operatorname{Sym}^p\mathbb C^2\otimes
 \operatorname{Sym}^q\overline{\mathbb C^2}$ and a parity.
[`TensorLaw`](XuGap/TensorLaw.lean) specifies the real group action
on pure powers. This is the component formulation of ordinary
finite tensor transformation laws, allowing arbitrary multiplicities.
For clarity, the passage from locally finite tensor multiplets to
this notation uses finite-dimensional complete reducibility. Split
by parity, polarize the tensor factors and use the Clebsch–Gordan
decomposition on each finite sum. Equivalently, split invariant
subspaces by averaging a Hermitian form on the compact real form
$SU(2)\times SU(2)$ and then complexify the Lie algebra. Stability
under the real Lorentz algebra is equivalent to stability under its
complexification for a complex subspace. A maximal direct sum of
irreducible copies exhausts the space, since any missing vector lies
in a finite multiplet whose intersection with the sum splits there.
This argument concerns tensors with finite orbits in the sense of
finite-dimensional spans. General infinite-component fields would
require another justification.

For $q$ the reference phased dotted charge,
[`TensorWard`](XuGap/EuclideanRows.lean) says that the left Cartan
action on a $q$-closed point field is $q$-exact in this same space.
It is precisely the local cohomology input of §8 and B.1, lines
1597–1606. This application takes the identity as given. The
[spin rates](formal_spin_rates_review_dec28.md),
[boost weights and current](formal_physical_weights_review_dec28.md)
and [Casimir decomposition](formal_tensor_content_review_dec28.md)
are derived. In particular, the inverse longitudinal weights are
$(p/2-i)+(q/2-j)$ with the two symmetric-power indices $i,j$.

### One ordered expansion and a nonzero scalar

The point scalar $s$ names the FZ scalar and $l$ names the identity.
[`ScalarSource`](XuGap/ScalarSource.lean) fixes the latter's matrix
elements on every smooth pair to their inner product. Write
$v=\langle\Omega,s(0)\Omega\rangle$ as a form value. With the
same truncation and finite part used throughout,
[`WilsonIdentity`](XuGap/WilsonIdentity.lean) assumes invariance of
both fields and
$$
 \operatorname{collision}(s,s)-v^2 l=qY_{\rm ring},\qquad v^2\ne0 .
$$
Here $Y_{\rm ring}$ is the ring primitive. The Lean parameter `Y`
in `ContinuumGap` denotes the separate exceptional tensor of the
curl. The local relation and its nonvanishing are the two inputs
at lines 840–43. The coefficient $2v$ in the differential for
$h=2$ is nonzero. No calculation of a magnetic period is used here.

Take $r=\exp(-t)$ and sites $\pm r\omega/2$ at unit direction
$\omega$. [`CollisionList`](XuGap/CollisionList.lean) records the
scalar pair, both orders of the scalar with the first descendants
and the null current, and the displaced gradient, curl and two odd
terms on the coordinate axes, again in both orders. The last three
carry the displacement factor $r$. No estimate on an unweighted
version of those three rows is needed.

The following explains the coordinates used for the covariant
finite truncation of Appendix B.3, lines 1634–98.

1. A [finite window](XuGap/CollisionWindow.lean) retains whole spin
   copies. The scalar, eight dotted variations of the current,
   sixteen mixed variations, sixteen derivatives and five entries
   of the exceptional tensor span the named inputs. The theorem
   `TensorBasis.collision_window` supplies capacity. The window
   used here has to cover the list **and** support the stated
   expansion. Taking the finitely many full copies meeting these
   generators suffices for the input coordinates.
2. A covariant finite coefficient tensor on the invariant span of
   the required ordered pairs can be written on the whole finite
   input tensor product. Average a positive inner product over the
   compact spin group and parity. Precompose with the equivariant
   orthogonal projection onto that span. This extends the coefficient
   tensor by zero on an invariant complement. It requires no error
   bound for arbitrary complementary pairs. Independent zeroing of
   individual components need not commute with rotations.
3. In the chosen Pauli convention let $X(x)$ have diagonal
   $x_0\pm x_3$ and off-diagonal $x_1\pm i x_2$, with the plus sign
   in the upper right. With $W=\operatorname{diag}(-i,1,1,1)$,
   $g(\omega)=iX(W\omega)$ lies in $SU(2)$ for real unit $\omega$,
   and $g(e_0)=1$. Left multiplication by $g(\omega)$ sends the time
   pole to $\omega$. The entries of $g$ and its inverse on the sphere
   are linear in the real coordinates. Transporting the polar tensor
   by $(g,1)$ on the output and inversely on the inputs gives a
   polynomial of bounded degree because the tensor powers and the
   truncated output are finite. Stabilizer equivariance makes the
   result independent of the chosen rotation. Thus one may use
   [`PolynomialRows`](XuGap/PolynomialRows.lean) with sufficiently
   large degree. Angular monomials may be redundant.
4. Choose a basis of germs at $t=+\infty$ from the finite list of
   scalar radial functions. The remaining functions are constant
   linear combinations on one common tail. This is
   [`RadialBasis`](XuGap/RadialBasis.lean). Choose locally integrable
   representatives away from the collision. A change on a bounded
   annulus contributes an ordinary finite integral to the coefficient
   part and its negative to the subtracted remainder. It leaves the
   finite part of the total unchanged. The common [`FinitePart`](XuGap/FinitePart.lean)
   extends ordinary limits linearly. Extending such a functional
   beyond the needed span by a vector-space complement imposes no
   further analytic bound.

[`EuclideanRows`](XuGap/EuclideanRows.lean) assumes exact eventual
covariance of this common truncation on the finite input slots,
for parity, the adapted real planes after a time stabilizer, and
the left circle. This is where equivariance of the local coefficients
matters. An estimate on a covariance defect alone would need a
separate argument. The left phases give turns of $-\theta/2$ in
the 03 and 12 planes. On the adapted plane the two spin factors
give the boost at $\theta=i t$. Finite support makes each tested
entry entire. The [factorization and continuation](formal_euclidean_rows_review_dec28.md)
retain the original group element, including any kernel of the
spin map.

### Euclidean and spacelike estimates

[`SmoothSpectators`](XuGap/SmoothSpectators.lean) takes exterior tests
including compact smooth bumps in a separated neighborhood of each
pair of buffered Euclidean words. The central value equals the
one-insertion form between these two sector vectors. Continuity in
the spectator displacements and integration against each such bump
suffice. Shrinking bumps are used for detection only. The derivation
of [totality and detection](formal_smooth_tests_review_dec28.md)
keeps them out of the error estimates.

[`SiteData`](XuGap/SiteData.lean) provides differentiable ordered
observations for distinct insertions within the exterior radius of
each probe. [`SeparatedTests`](XuGap/SeparatedTests.lean) requires
linear combinations, both signed charge Ward moves, and the two
independent site derivatives with the Wick factors. The minus in
the variation of two odd insertions acts on the second term.
[`ExteriorTurns`](XuGap/ExteriorTurns.lean) specifies the actual
one- and two-insertion pullbacks. The tests must include their
translates under these rotations. All identities are required only
on the corresponding separated regions.

For each probe, the rotation orbit must lift continuously into one
complete countably based uniform complex test space with a fixed
positive exterior radius. [`ExteriorSpace`](XuGap/ExteriorSpace.lean)
requires continuous linear evaluation at each fixed insertion
configuration used there. In the usual distribution formulation,
take smooth functions supported in a common compact subset of the
separated configuration space. The image of finitely many compact
supports under the compact rotation family is compact and stays
separated. The seminorms of all derivatives give a complete
metrizable space since each derivative has a uniform limit for a
Cauchy sequence and these limits agree by integration along coordinate
lines. Pullback is continuous by the chain rule and uniform continuity
on compact sets. A finite sum of test types uses a finite direct sum.
The probes must admit the entire test space on this support.

The [pole estimate](XuGap/WindowPowers.lean) assumes for each ordered
entry, fixed pole turn and fixed exterior test a bound
$C\exp(-\delta t)$ on the difference of the tested product and its
series, multiplied by the specified rate $1$ or $r$, with $\delta>0$
and a sufficiently late threshold. These constants can depend on
that turn and test. Both the product inputs and the coefficient inputs
use the inverse turn. The compact parametrization by unit spinors and
$[-\pi,0]$ covers all directions. Finite interpolation on the inverse
spin orbits and the Baire argument on the common test space yield
the bound uniform over the sphere for each fixed test. See the
[compact turns](formal_compact_turns_review_dec28.md) and
[uniformity proof](formal_fixed_pole_review_dec28.md).

For each required **fixed** spatial direction, the spacelike
[`SurfaceRemainders`](XuGap/SurfaceRemainders.lean) take locally
integrable radial coefficients and the same expansion restricted
to the equator. They cover the two gradient components, the current
and the transverse primitive with both odd orders and the indicated
displacements. For each such word there are $m,b,\delta$ with
$\delta>0$ and one threshold for **all** natural $n$ such that
$$
 \|(1+H)^{-m}P_{1+n}\,\mathcal R(t)\,P_{1+n}(1+H)^{-m}\|
 \le b\exp(-\delta t).
$$
This follows by compression from the weighted form of B.3.
Conversely, coherence and weak scalar limits along one ultrafilter
give one bounded kernel with the same bound on every cut. The
[operator review](formal_surface_gap_review_dec28.md) explains why
there is no choice of cut-dependent threshold. This estimate remains
a physical assumption even when the Euclidean pole test is known.

## How the proof reaches the whole sector

The proof uses the following chain. The section numbers of the
[longer derivation](README.md) give details of the individual bounds.

1. [`AmbientGap`](XuGap/AmbientGap.lean) and [`SmoothPoleGap`](XuGap/SmoothPoleGap.lean)
   gather the locality and uniform estimates. [`IntegralGap`](XuGap/IntegralGap.lean),
   [`MomentGap`](XuGap/MomentGap.lean) and [`SeparatedGap`](XuGap/SeparatedGap.lean)
   take angular moments, the ordered common finite part and the Ward
   and position laws. [`FiniteSlotGap`](XuGap/FiniteSlotGap.lean)
   extends the coefficient action on the finite inputs.
2. [`SpectatorGap`](XuGap/SpectatorGap.lean) constructs the cap and
   uses [`WilsonIdentity.circles`](XuGap/SurfaceCircles.lean).
   The zero-mean angular inverse and the integrated radial primitive
   share the local table. The angular equation is obtained by
   integration by parts. The spacelike integral is taken on a
   physical ray. The endpoint correction subtracts the displaced
   single-current contribution, retaining the order of the two odd
   factors in B.2. This supplies oriented segments and then both
   physical circle relations. See [angular displacement](formal_angular_displacement_review_dec28.md),
   [weight](formal_orbital_weighted_review_dec28.md) and
   [matching](formal_matched_ray_review_dec28.md).
3. [`WardSpectators`](XuGap/WardSpectators.lean) obtains both rooted
   gradients with scale one and coefficients $v$ and $i\bar v$,
   the normalized stress system, and real component labels. The
   conjugate naming convention is adjusted on real fields without
   changing their smears. [`RootGap`](XuGap/RootGap.lean) uses a
   countably generated submultiplet closed under the needed actions
   and adjoints. Only the point-field span used for the tensor
   calculation is restricted. The sector, full local probe family
   and translation generators stay fixed.
4. [`RootComponent`](XuGap/RootComponent.lean) constructs spectral
   coordinates for the countably generated vacuum columns.
   [`RootTensor`](XuGap/RootTensor.lean) passes through the two
   curls with their own inverses and the real projected combination.
   The narrow momentum box, odd variation, centered zero-transfer
   term, finite boosts, strict timelike estimate and elimination of
   the null contribution enter the field and vacuum bounds
   (§§2.9–2.16). With $0<E\le1/8$ one gets, for every real
   component $D_I$, an $R_I\ge0$ bounding its compression by
   $R_IE^5$, strict vacuum smallness, and an inner transfer tail
   at most $R_IE^5 2^{-3n}$. The geometric sum costs $8/7$,
   included in $R_I$. No countability of the full Hilbert space
   is postulated.
5. [`SectorLift`](XuGap/SectorLift.lean) uses the actual
   [smear identities](XuGap/PhysicalSmear.lean), the
   [measurement orbit](XuGap/PhysicalMeasurement.lean), the
   [uniform small-region estimate](XuGap/SmallMeasurement.lean)
   and the [fifth-power lift](XuGap/FifthLift.lean).
   At $r=\eta/E$ the centered compression of the local contractions
   costs $C\eta$. Short smooth columns and graph approximation,
   followed by uniform separation, turn strict vacuum smallness
   into $B(E)=o(E^5)$ for the maximum compression (§§2.17–2.23).
   This is a direct proof on physical bands. An alternative construction
   of an ultralimit in the auxiliary field project has its own
   statement and evidence requirements.
6. [`PhysicalQuadratic`](XuGap/PhysicalQuadratic.lean) uses the
   transfer split, the same stress system and the quadratic
   intermediate-band estimate. The finite sum of the $R_I$ is a
   common tail constant. The real bootstrap (§2) gives a positive
   starting scale $a$ with zero compression at $a/2$.
   [`SectorConclusion`](XuGap/SectorConclusion.lean) applies the
   charge estimate at $e=a/4$ and the translation identity on the
   full cyclic family. The bounded operator $HP_e$ vanishes by
   density. Invariance and uniqueness give the vacuum range.
   Lorentz covariance excludes all other support with mass below
   $e$, by reaching positive energy below the cut with a boost.
   [`ContinuumGap`](XuGap/ContinuumGap.lean) then writes the
   projection on each vector, adds the vacuum annihilation laws and
   retains the forward inequality with the very same $e$.

## Reproducing the dependency check

Follow the [pinned installation and replay](README.md#5-reproduction).
The optional [read-only query](h1_scope.lean) starts at the composed
theorem in Lean's checked environment. After the Lake build one can run

~~~sh
lake env lean -j2 --trust=0 h1_scope.lean > /tmp/xu-h1.tsv
awk -F '\t' '$1=="AXIOM"{print $2} $1=="NODE"{m[$2]=1;n++}
             END{print length(m), n}' /tmp/xu-h1.tsv
~~~

On the proof revision this gives `propext`, `Quot.sound` and
`Classical.choice`, with 9,268 local constants from 1,008 modules.
The `NODE` rows give defining module and constant. `TYPE` and `BODY`
give dependent and dependency names, with priority to type references
and with self-edges omitted. Local includes the two possible foundation
modules. The count includes generated declarations, definitions,
constructors and projections. Intersecting the local nodes with the
5,062 declared public theorem names of the 1,347-module suite gives
3,540 names. Auxiliary developments and alternate derivations also
belong to the full suite. This inventory is a reading aid. The official
[checker](verify.py) replays every pinned source in a fresh directory,
verifies the declarations and binds the distinct review. Evaluation
of the query adds no theorem, proof assumption or scoring rule.

Signed 28 December 2026 UTC by OpenAI Codex GPT-6 `/root` under
Li Botao. All AI reviews cited here are internal.
