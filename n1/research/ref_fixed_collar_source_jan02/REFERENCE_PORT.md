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
certificate requiring pointwise density equality for every real β.
The proof of sameTop now uses the same physical mesh, real β equality,
and two exact reference identities, with no hard capP/represents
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
almost everywhere. Rewrite via the exact ReferenceStart identity.
CommonReference.referenceEnvelope is a native candidate for this
proof. No extra envelope hypothesis or mass gap is introduced.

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
pointwise ReferenceStart identity plus the derived Envelope. In
particular Buffered.Shooting.topForm describes a donor based on hard
Vale.launch; simply changing Brioche.boot does NOT construct the
soft donor or yield the marked transfer. The latter requires separate
proofs on the same selected fixed-collar family.

## Status

Standalone lemmas in SoftCutoffPacket.lean independently replayed.
All native integration files above are candidate drafts pending the
shared native import closure and actual end-to-end compiler proof.
No scored theorem, no alteration of any rubric or receipt.
