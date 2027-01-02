# Fixed-collar common-reference delivery and frame transport (candidate native port)

This is an uncompiled native integration draft, not an additional score. The
core physical reference is independent of the chosen pilot, the running
threshold, and the solution. Let r be a fixed collar strictly below J.k
and choose the smooth plateau ψ from SOFT_START.md. In native variables
n is the physical spin mesh, while More n is the doubled gauge mesh. The
reference is

    c0(u) = ψ(chord(u)^2 / r^2),
    w_β(U) = exp(-β energy(U)) ∏_{p in Face(Per(More n))} c0(faceValue U p),
    R_n(β)(U,τ) = w_β(U) changeM(U, babyM).

The normalized Wilson scalar equals Paper.Target.wilsonWeight times
the explicit common constant exp(-β * #plaquettes). That constant must
be restored or canceled in the exact normalized comparison, not ignored
in an unnormalized equality. This is NOT Vale.capP: a nonzero w does
not imply no running-threshold flags. It can be nonzero on forced fields.

## Concrete source interface and native reselection

The three separate candidate patches retain the hard law as their old
default and add only a concrete beta-indexed GramM law:

* Pull_P.topLaw.patch: boot is equality of the actual top GramM to that
  law evaluated at the selected real coupling.
* Parcel.topLaw.patch: the law can depend on the structural pilot for
  old hard callers; fixed-collar calls must use the fixed Branch.start
  law and ignore pilot dependence.
* Brioche.topLaw.patch: apply the same concrete law to the transfer
  history. Existing default hard constructors remain as before.

They passed git apply --check on the pinned native source, but were not
applied. InterfaceDefault.lean independently validates the Lean default
parameter pattern. Neither arbitrary Prop defaults nor a law fitted to
the particular elected solution are acceptable.

CommonReference.lean defines startLaw **from A.start** and a ReferenceStart
certificate requiring density equality on FleetS for every real β, and the native threshold-null condition.
The proof of sameTop now uses the same physical mesh, real β equality,
and two exact AE reference identities, with no hard capP/represents
assumption. Hop.same.patch transports this Same witnesses to the existing
same_descent and solved_descent. ReferenceDelivery.lean is the candidate
native Parcel.send_reference: it retains all wear, charge, payment,
canonical, partition and exact-history equalities, changing only the
startup boot proof and the returned exact source certificate.

The next genuine obstacle remains MeterQ_ridge, DActual.earn and its
Prepared family. They are explicitly hard-typed in existing source.
The fixed-collar family must be rebuilt for every period/scale, using
Bon and ReferenceStart certificates, commonTopReference at overlapping
budgets, and the same VolumeRate analytic selection with fresh
zero-offset branches. The old hard family is not a witness.

## Full finite-volume envelope and frame

A finite-volume envelope for the *actual* soft source follows from
existing generic native theorem Budget.Read.denInt (Girt.sailW), not
the hard launch specialization Girt.Ward wing_h. At any admitted real
β, Bon.cap gives Charged for the actual real start array, hence
Charged.toCost.lot for its constructed GramM. The cape Roof is safe on
every Orbit configuration; its paid guard shrinks by J.hr.le. Its
measurable repaired read and compact guarded field give the full
Envelope on every raw Orbit field, not just on cutoff support or
almost everywhere. The exact AE ReferenceStart identity transfers integrability, not an unconditional pointwise envelope.
CommonReference.nativeStartEnvelope and referenceIntegrable are native candidates for these two proofs. No extra envelope hypothesis or mass gap is introduced.

NativeSoftFrame.lean drafts the actual zero-step covariance with the
literal normalized scalar above. Wilson.energy_gauge and face_gauge /
Gauge.chord_conj prove scalar gauge invariance. If w=0 both sides of
the frame identity are zero by linearity. If w≠0, any plaquette with
chord≥J.k would have chord>r and its cutoff would vanish, contradicting
the finite product. Hence flags J.k U=∅, not flags (running t) U=∅.
The existing Roof.lamp gives S l (U,τ)=U, so the raw field is guarded
by the existing Roof.paid and J.hr.le. Apply Hive.honey_x to the raw
ket and pull the common scalar through the linear action. This handles
the zero-step of Ups.Fawn.harpy; its induction hypothesis propagation
uses the unchanged native stove wear and gauge-covariant transport.
No native compilation is claimed yet.

There are further consumers: Paxos.Port.Brioche.hot currently exports
hard pointwise capP; Buffered.Shooting.cap_density and Ups.Block
also use that hard reference. A soft consumer must use the independent
FleetS ReferenceStart identity plus the derived native Envelope. In
particular Buffered.Shooting.topForm describes a donor based on hard
Vale.launch; simply changing Brioche.boot does NOT construct the
soft donor or yield the marked transfer. The latter requires separate
proofs on the same selected fixed-collar family.

## Status

Standalone lemmas in SoftCutoffPacket.lean independently replayed.
All native integration files above are candidate drafts pending the
shared native import closure and actual end-to-end compiler proof.
No scored theorem, no alteration of any rubric or receipt.

## Exact pivot reselection refinement

ReferenceReach.lean ports the same induction in Ladder.Exponent using a
ReferenceFactory that returns actual Bon and FleetS ReferenceStart
for every requested structural Spine under the Month. It keeps the
base in_window, propagation barrier and same numerical hop, but
substitutes pay_next_same/commonTopReference for the hard retag.
The auxiliary aperture can now be omitted from the factory: it is a
fixed physical collar, not the old running cutoff.

ReferenceMove.lean ports pay_switch_same to the fixed physical law and
drafts exact_selected_reference. For each positive depth the original
analytic positive-slit solution is already a solution at zero offset
on the newly fitted actual reference branch. The compensate price
bounds the new bottom denominator directly. At depth zero solve the
new branch ordinarily. This avoids relying on uniqueness or on the
old offset_removed_late comparison against a different hard launch.
The next step is a concrete native ReferenceFactory and the rebuilt
MeterQ/DActual ridge on these actual selected solutions.

SoftFrameTransport.lean contains the algebraic frame support lemma used
by this port. It was replayed in Lean 4.32.0 with trust=0 and
warningAsError=true; the only axioms are propext, Classical.choice,
Quot.sound. InterfaceDefault.log records the independent default-law
syntax check. The native integration files remain uncompiled.

### New-pivot admissibility check

Write s_i = strip(hat(x,i)), R_x = s_0/8, δ = τ R_x and 0≤τ≤1/8.
Then 0≤δ≤s_0/64. For the paid old slit solution, the native fixed-point
kernel gives membership in BetaArea(1/4,0), hence at every i≤k the
distance from the old pilot I_i is ≤s_i/4. The new pilot on the
same structural Spine is I_i+δ exactly, while the new strip
s'_i=strip(hat(x+δ,i)) satisfies s'_i≥s_i because δ≥0.
As s_i≥s_0>0, the new distance is ≤s_i/4+δ≤17s_i/64<s_i≤s'_i.
The bet's imaginary part is still zero, so this is actual RealQ on
the NEW branch. Old existence is legitimate since |δ|≤R_x/8<R_x.
At level zero the old anchor is x+δ, exactly the target zero-offset
anchor. On the common top mesh the copied bet has the same real
coupling on both sides, and both independent exact reference
certificates identify the FULL Wilson-weighted Fock density on their FleetS intersection,
not just a scalar normalization. Their equality supplies Same,
so service_same / same_descent / solved_descent yield the actual
new fixed-point identity with its fresh native correction arrays.
The existing compensate_cost then pays exactly the depth-independent
bottom bound on the switched branch, not a comparison against a
hard history. At k=0 we solve the new branch separately, as there
is no positive-depth switching premise.

## Exact sweep and signed-key regular receiver

The revised NativeSoftStart no longer accepts a caller-supplied Sweep
covariance premise for forceEntry_budget. Face.send_price uses both
inversion and conjugation invariance; H03.touched_send maps the FULL
fine-link touched support. The bijective face reindex moves the unique
whole-packet multiplier and never distributes it to anchors. Under
polarT(true), Reef.echo_t and the exact chord symmetry Reef.cool retain
the multiplier. The native Retag.Entry shape_turn argument retains
Used, exact flags, tagEnergy and cardinality of the widened patch;
replacing minted with the fixed collar payload therefore supplies the
actual Dark face transport at the same quote (no additional factor).
CollarSweep.lean verifies the generic complete-support reindex in Lean.

For the regular residual, complex conjugation on SU(2) is a fixed inner
automorphism, by the half-turn J=[[0,1],[-1,0]], det J=1. Native
Toron.corner gives the exact general fundamental row form
[[a,b],[-conj b,conj a]], then J U J^{-1}=conj U. SU2Echo.lean has the
Lean-checked 2x2 matrix identity. Native echo_inner uses the existing
SU.unitaryRow for J and group.mat injectivity. Thus accrual_echo is
exact Reef.echo_t + surplus_conjugate, including the complete fourth
Taylor diagonal in the sixth-order residual. Neither approximate
small-field symmetry nor an unverified derivative of a cutoff is used.

NativeRegularStart is the candidate grouping of the existing signed
WilsonStartup.Start terms by their exact Scree.Hub: each signed Key has
its native anchor and complete fine skin support. Use -Start.weight
rather than +Start.weight because the native GramM.board inserts
+exponentL whereas WilsonStartup.Gas evaluates -additive. The
candidate reuses Start.accrual_regular, accrual_fit and accrual_null,
Taxi.OriK, the generalized exact scalar_press, and zero Hessian at
identity via iteratedFDeriv_fun_sum_apply. The key permutation and
its native sweep orientation supply the regular face covariance.
All native code remains candidate until the shared native import
closure completes.

## Boundary correction: strict mask versus strict flags

The native registry has an explicit FleetS premise, and the regular
Scree.numbE uses pingS requiring chord < t whereas flags require chord
> t. On chord=t the residual term can be omitted despite cutoff=1.
Therefore the actual native density is identified with the full physical
fixed-collar density pointwise on FleetS, and almost everywhere from
Rue.IsleB/ae_fleet. The earlier all-field identity wording is superseded.
This does not weaken the native Same comparison, which is AE by
definition, and retains the full raw Fock state in that identity. The
actual native density has a full-field Girt.sailW Envelope regardless of
this boundary; referenceIntegrable transports only integrability. The
physical reference defined on all raw field configurations has a separate
compact-support guard proof for its own envelope and gauge frame.
Gauge action preserves FleetS exactly by face_gauge/chord_conj, so the
actual native zero-step frame follows AE from its exact physical frame,
not from an assumed pointwise equality at the excluded boundary.

The physical reference Envelope is drafted directly in NativeSoftFrame,
not inferred from native AE equality: c0 product nonzero implies that
the repair flags J.k are empty; the actual measurable Loom is then
the raw link field and its guard follows from the native paid Roof.
Thus w(U) changeM(raw U,babyM) equals w(U) relV(vanilla,Loom U) on
every Orbit field, including zeros of w (both sides exactly zero).
The all-field scalar is continuous on compact raw gauge configurations;
the full ket envelope uses Girt.refill and house_k on the compact
guarded repaired field. Girt.kitE then supplies the all-field product
Envelope. This proof is independent of strict running thresholds.

The grouped-anchor fee equality and SU(2) matrix inversion/echo identity
were both independently replayed in Lean trust=0, warningAsError=true
(standard axioms only); see RegularGrouping.lean and SU2Echo.lean/logs.
NativeRegularStart now drafts the exact regular PressB, IncX, Ionic
and mintv checks and the fixedStart_film using complex plus/minus.
The draft fixedComponent_paid combines these with the hard scalar
force proof at its existing TagRoom charge. Native compilation and
the exact FleetS startup density identity are still open.

## Actual scalar identity draft on FleetS

Registrars.charts.patch extracts registry_of_charts in the original
module, where its private represented/inj_choice lemmas remain
available. It is generic only over the actual packet amplitudes and
requires the exact native anchor sum; it cannot select a different
registry. Energy.echo.patch exports the existing private exact
CP-symmetrized channel identity, no change to its proof. Both passed
git apply --check against the pinned native source.

NativeSoftIdentity drafts the complete startup scalar chain:
the old chart equivalence cancels each widened patch cardinality,
the old halo-B charge is paid exactly once after widening the
compulsory graph, every nonunit cutoff plaquette has a single
compulsory widened component containing its entire touched set,
and the scalar hard gas is the fixed cutoff product times the
complete hard debt exponential. The regular signed-key terms have
exactly the native negative Startup.weight, and the native shoreK
identifies pingS with Healthy on FleetS only. Averaging both exact
channel_split identities uses the true CP solvent channel and
same-threshold tag debt; invariant signed residuals yield precisely
beta times full Wilson energy. Finally map the scalar through
moldV, its multiplication and exponential, the projected tank,
and Vale.curtain. Raw Loom equality is used only where the cutoff
product is nonzero; zero product fields vanish by linearity. This
candidate is a full physical Fock density identity on FleetS,
not a bare scalar normalized statement, and not yet native checked.

## Actual fixed-ready supply, literal binding, and adjoint phase (candidate follow-up)

The candidate `NativeSoftFactory.lean` connects the fixed collar to the original
`Timing.afford` order-six/power-two ledger, not a new margin hypothesis. With
(A' = \max(A,1)) from `Taxi.ori_u`, original real/imaginary polygon bounds
are each at most (2y) for large (y). Original `book(2y)\le y^{-1.1}`,
and `dleaf\ge 1/(2y)` eventually, so (Ay^{-1.1}\le dleaf/1000) once
`log y ≥ 10 log (2000 A')`. This preserves the original capacity, geometric
strip, trial band and exact selected scalar. The verified standalone
`FixedPlateau.lean` establishes the intended smooth plateau: one for its
normalized chord-square argument ≤1/4, zero for argument ≥1.
The original FleetS almost-everywhere qualification remains mandatory.

The candidate `PaperBareBridge.lean` uses the literal target's normalized
operator norm squared (existing `Paper.Step24.size_trace`, not a Frobenius
norm), positive face ordering, native-to-literal unitary group isomorphism,
and uniqueness of normalized Haar on each link, then product Haar on all
links. The scalar Wilson discrepancy is exactly the gauge-independent
`exp(-β * number_of_faces)`; only normalized ratios cancel it. This
does not itself identify the fermion readout.

The candidate `NativeMasslessPhase.lean` eliminates the native chart phase
in the adjoint specialization: `SU.Pair.pairM` is independent of its
auxiliary argument, so `palt` and `postC` are constant. On each actual
guarded path segment, `CoinG.fresh` supplies `PairsB` and the `rail_g`
Gaze. The coincident clause gives exactly zero `openC`; hence native
torque, antler, tread, cost, song, hum and candle vanish. Independently the
matrix defect in `Slow.inter_hop` vanishes exactly by constant local
pairing, hence `band.antiunitary` yields (P C=C\bar P) with zero error.
Here the finite Wilson-kernel admissibility band does not assume a
continuum or physical overlap mass gap. The `Salary.determinant_filled`
identity has shrinkV=1 for a projection P and unitary C, so the filled
donor is unit norm. Thus the physical one-block `changeM` can be the
actual `filled P C` itself, including physical overlap zero modes.

**Important unresolved seam difference:** literal Paper.Target reads
`opposite N` (coordinate N/2), whereas native `anticut N` is −1.
Basis transport alone does not identify the sign projector. A real
site-sign diagonal map z(x)=(-1)^(number of coordinates with representative
strictly greater than N/2) changes these cuts by a coboundary, including
the wrap link. This conjugates the Wilson kernel and sign projector and
preserves the constant quaternionic pair. Every raw ordered fermion
must be transported with its site sign; local even words are invariant
but separated odd words require the correct chart pullback. No unqualified
all-word equivalence is claimed here.

All three Native/Paper candidate modules need native replay; no rubric
or gate credit is claimed from these source-shaped drafts.
