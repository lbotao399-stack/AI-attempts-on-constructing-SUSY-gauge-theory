# Exact native Fock bridge to the existing all-degree paired Wick theorem

The original source already has a full all-rank old-convention
identity, not just a finite Pfaffian test:
- overlap_actual_source_20261231/occupied-car/src/NativeLinkedRaw.lean,
  actual_raw_occupied_equals_gaussian.
- overlap_actual_source_20261231/occupied-integrated/ActualForwardRaw.lean,
  original_raw_forward_matrix_element (actual even N, nonzero cutoff,
  GoodPairs occupied range, arbitrary ordered source rows; odd k vanish).

These use the custom exterior PFock on PairSlot p = Fin p × Fin 2,
where pair count is 6N^4. They do not yet assert an identity of
vectors in the separate November YM.CF.Fock.Wave model. The exact
inter-model bridge should be implemented without comparing arbitrary
normalized occupied representatives, which would leave an unknown phase.

## Common CAR generators

In XuGap.ActualU2PairParticleHole, partner(i) swaps the second Fin2 slot
and s_i=pairSign(i.2) is +1 on slot0 and −1 on slot1. Existing
xOp/yOp are, for a plus pair, X_i=s_i c_partner, Y_i=s_i a_partner,
where c is exterior creation and a is exterior contraction.
For a minus pair X_i=a_i, Y_i=c_i. In
ActualU2FieldExteriorRepresentation, contactB on the row e_i is
Γ_i s_i evaluation at partner(i), and
fieldLinear(e_i)=X_i−Γ_i s_i Y_partner(i). For plus this is
s_i c_partner−s_i s_partner a_i=a_i+s_i c_partner. For minus it
is a_i+s_i c_partner. Thus in both chiralities exactly the same
raw operator L_i=a_i+s_i c_partner is obtained. This calculation
uses the old C=−JΓ contact; the independent literal C sign
substitution maps raw sources into this convention exactly once.

On the November Fock side the corresponding matrix expression
RawSource.raw(pairJ) i=takeF i+prong put pairJᵀ i reduces to
takeF i+s_i put partner(i) by the single nonzero entry of J.
Its anticommutator is zero by native Coord.put_put, take_take,
mixed and Jᵀ=−J. The two models therefore have the same CAR
representation relative to their scalar vacua, not just the same
quadratic norm.

## Explicit representation map

For the common finite pair index I, let E = ExteriorAlgebra ℂ (I→ℂ)
and W = YM.CF.Fock.Wave I. Define creationLinear(v)=Σ_i v_i put_i.
It squares to zero by the native put_put anticommutator, so lift it
to an algebra homomorphism Q:E→ₐ[ℂ]FC I. Define the linear map
V(x)=acts(Q(x), vacuum). It sends the scalar vacuum 1 to the native
vacuum and exterior creation to native put by Q.map_mul and
Fock.act_mul. For contraction, prove by the original
CliffordAlgebra.left_induction:
- scalar: annihilation scalar=0, native takeF kills vacuum;
- add: both maps are linear;
- iota(v)*x: custom contractLeft_ι_mul and native mixed CAR give
  the identical formula v_i V(x)−create(v) V(contraction_i x).
Thus V intertwines both creation and contraction on *all* exterior
elements. Combining the preceding generator calculation and
finite linear extension gives V(fieldExterior(F)x)
= acts(nativeRawAlgebra(F),V(x)). This is an exterior algebra
homomorphism on raw fields only. The centered changeForm/contact
map is not assumed to be multiplicative.

V maps the ordered basis monomial for each finite subset exactly to
basisKet of that subset. Induct on the sorted ascending list of
indices: empty maps to vacuum; adjoining a smallest i to a subset
s contributes native put_act parity i s=1 because there are no
lower occupied indices. Any other order's sign follows by the same
CAR. Thus V is a basis isomorphism, and the custom reference
functional (restrict to plus slots, then full top coefficient)
is the native inner product with basisKet(plusSet), provided the
plus slot order is the same. The custom pairedPlusEquiv orders
whole plus pairs with internal slot order 0,1. Any deviation from
ascending pair order permutes entire two-slot blocks and is even.
Therefore there is no orientation phase in the reference bra in
the common PairSlot order. Pair-to-physical-slot transport is then
the exact Fock.cartsL relabeling, not a guessed permutation sign.

## Occupied line phase

A GoodPairs list of the actual occupied range supplies orthonormal
columns (u,−J bar u). Complete these to a unitary U with the given
occupied columns in consecutive pair order (complete the orthogonal
complement independently). On the corresponding sorted index
subset s, the compressed donor U† J bar U is exactly a block
diagonal sum of J2=[[0,1],[-1,0]] with internal order 0,1. Its
principal Pfaffian is exactly 1; this follows from the Pfaffian
Laplace recursion on the first pair, with empty Pf=1. It does not
require the physical overlap determinant to be nonzero. The native
Fock.placed and stratum_pf identify filled(P,J) with that principal
Pfaffian times wedge(U,s), hence exactly wedge(U,s), not merely a
unit vector in the same line. Fock.wedge_min describes wedge(U,s)
by applying creation of U columns in ascending order to vacuum.
By the V intertwining of exterior creation this is exactly V of
the original custom pairWedge of the GoodPairs columns. This
supplies the same actual occupied ket used in the custom source
identity, including rank zero and mismatched plus/occupied rank.

When transported through the exact color and seam unitary T into
the actual native Single order, Fock.filled_twist and relabelF
preserve this phase. The native reference mateK is exactly
filled(tickA,C_native) via Dial.constB, not an independent choice.
The raw changeM phase and normalization are eliminated by the
constant adjoint donor and exact finite Wilson quaternionic
projector (NativeMasslessPhase candidate). No inverse of D or
physical mass gap enters.

The remaining native proof tasks are to certify V's basis
and intertwining lemmas against the actual two existing libraries
and to discharge the principal Pfaffian one with the exact
native pf recursion. This is a precise source registration path,
not a claim that the old source theorem is already compiled
against the November Fock implementation.

## Canonical completion of actual occupied GoodPairs (source-level reduction)

No arbitrary choice of full frame extension is necessary. For E the
original Euclidean field space, write A(v)=J conjugate(v), with A²=-1,
and S=occupiedRange N U. The actual source
`ActualLinkedQuaternionic.occupiedRange_invariant` gives A(S) ⊂ S
for the given original cutoff. For x∈Sᗮ and y∈S, put y'=-A(y)∈S.
Then A(y')=y and ⟨y,A(x)⟩=overline(⟨y',x⟩)=0 by the actual
antiunitary_inner theorem. Hence A(Sᗮ)⊂Sᗮ. The original
`quaternionic_basis_exists` supplies a GoodPairs list K for Sᗮ.
For the already supplied GoodPairs list L for S, L++K is GoodPairs
for the top submodule E: all cross terms vanish by orthogonality;
the span equals S⊔Sᗮ=E by Mathlib's finite-dimensional orthogonal
projection theorem. The source candidate `ActualPairedCompletion`
spells out these lemmas and the full count from an orthonormal basis.
No external hypothesis, mass gap, or gauge-field dependence in a
choice of ordering is required in these reductions.

Write H=L++K. For each flattened pair index (a,b), b=0,1, take
w(a,0)=H[a].1, w(a,1)=H[a].2=-A(w(a,0)). The GoodPairs inner
products imply that the w are an orthonormal basis. The index
cardinality equals 2*pairCount N, so H.length=pairCount N. Define
U_{i,(a,b)}=(pairedVec N w(a,b))_i, using that *same* list order
and casting the pair index by the proven length equality. Its
column Gram matrix is exactly I by `pairedVec_dual_inner` and the
orthonormality; this supplies an actual U∈unitary in native PairSlot
coordinates (not det-one). Let s be the slots with a<L.length.
Because H appends K, the first 2|L| columns are exactly the paired
columns of L with no reorder or offset. Since the actual old
occupied projection is self-adjoint idempotent and its range is S,
P U[:,(a,b)]=U[:,(a,b)] for a<L.length; it is zero otherwise,
by self-adjointness and membership of the column in Sᗮ. This gives
P=U cutM(s) U†. For the paired donor J_p, the compressed element
(U† J_p bar U)_{ij}=⟨w_i,A(w_j)⟩. If j=(a,1), A(w_j)=w(a,0);
if j=(a,0), A(w_j)=-w(a,1). Orthonormality gives precisely +1 at
row (a,0), column (a,1); −1 at its transpose; zero elsewhere.
In particular the prefix principal Pfaffian is +1 from Laplace
recursion using adjacent ascending paired slots. This bypasses any
unknown phase in a general orthonormal extension. The exact same
list L appears in custom pairWedge and in native wedge by `wave_columns`
with ascending prefix, so native filled(P,J_p)=V(pairWedge(L)).
The proof is valid for empty L (vacuum) and full L alike; a vanishing
physical overlap vacuum pairing is not divided out.

The typed completion is source-only pending strict native replay.

`PairedRawAlgebraBridge` extends the exact generator identity to every
linear row by the finite coordinate sum, then to arbitrary ExteriorAlgebra
elements by CliffordAlgebra.left_induction using the two raw algebra maps.
`FixedLiteralMark.arbitrary_fock_transfer` separately transports the
resulting arbitrary physical mark through the same native color+seam
unitary as both vacuum vectors. This transfer is linear in F and does
not invoke the centered contact map as an algebra homomorphism. The
literal Berezin read itself is also linear in F, so the all-degree ordered
monomial theorem suffices by the exterior basis (including degree zero,
odd degree, repeated rows, and vanishing zero-mode pairings). These are
source candidates until their exact native replay succeeds.

The same ordered-pair Pfaffian proof applies to the reference chiral
subset, which is not generally a contiguous prefix. Enumerate the
actual plus pair labels in ascending order; lift every label to
its two consecutive slots. The resulting occupied set is exactly
plusSet(nativePlus), and `CanonicalPairFrame.ordered_lifted` proves
that the compressed donor (with U=identity, since chirality is already
diagonal in the paired index) has principal Pf=1. Hence the native
filled reference equals basisKet(plusSet), the same vector as in
`PairedReferencePhase.transported_reference_phase`. The native
reference transfer is absolute, not a ratio of two possibly
vanishing vacuum pairings; only the fixed global massIntegral
normalization is divided out.

`LiteralPairedNativeRead` now lays out the entire actual raw field
receiver. Its key order equation is
`targetRows N f j (sameSlot N (pairToTrue N i)) = pairedRows N f j i`,
directly by cancellation of the existing `slotEquiv` and `pairToSlot`.
Thus every original row, even an odd separated one, is carried by
the exact old translated coordinates before the separate physical
seam (and before color rotation). Native `cartsL` preserves inner
products and intertwines the raw linear row operator by finite
Fintype.sum_equiv. The all-word theorem applies to every f; any
literal row v is obtained by f(j,p)=v(j,slotEquiv p), since slotEquiv
is a bijection. Finally `ExteriorAlgebra.lhom_ext`, as used in the
actual Paper.Grassmann change-of-variables theorem, extends both
linear marked reads from `ιMulti` to every F. No claim is made that
these new inter-model source candidates have passed the strict native
build yet.

The final actual native source `FixedLiteralCompleteRead.actual_marked_read`
composes `literal_all_native` with the checked absolute even-period mass
orientation, actual native phase elimination, and simultaneous raw Fock
transport. There is a separate necessary one-body identity:
`ownerPi N (ofE ∘ U) = positivePart opposite (ofE ∘ links U)`.
This uses **actual** `Paper.hermitian_is` to identify the two Wilson
matrices, `targetCut=opposite`, and `Paper.links_is` to identify the
same doubled fine product links after the group isomorphism. The
remaining native field admissibility is precisely `Guard U e` from
the existing paid Roof, obtained via `fixedWeight_unflagged`,
`Roof.lamp` on the actual tags, and `(Roof.paid y).shrink J.hr.le`
on nonzero fixed-cutoff support. The strict running threshold is
irrelevant to this last proof. The reference donor is constructed
independently of the tag as the fixed color/seam congruence; an
arbitrary constant Ballot field exists and is used only to invoke
`postC`, which is exact constant in the adjoint specialization.
No assumption that the physical overlap matrix is invertible or
that its vacuum pairing is uniformly separated from zero is used.

The actual physical period has no extra evenness premise: by
`Vale/Inca.lean:val_e`, `cell(m,B,L,l)=CSide(mesh(m,L,l),B)` and
`CSide m B=More m * B=m*2*B`, so it is always even and ≥2 for
positive side parameters. `FixedLiteralCompleteRead.actual_period`
records this directly for any actual physical mesh. The same
physical raw family is used for the numerator and the F=1 vacuum.
The actual finite `step03` positivity of latticeIntegral(1)/massIntegral
then supplies a nonzero denominator in the exact normalized ratio;
there is no uniform-in-volume or overlap spectral gap assumption.

The actual selected-start binding is now explicit in
`BranchReferenceMarkedRead.selected_reference_literal_read`. Its
`ReferenceStart` comes from `fixed_factory_of_ready`, which already
uses the native `fixedStart_density` on FleetS; `represents_of_referenceStart`
upgrades this to the actual chosen real bet b by `ae_fleet` and
`gram_topLaw`. The reference top equals `physicalRef` definitionally:
`YM.Extra.WILSON_STARTUP.Face.Cell n = Face (Per n)` and `traceCollar`
exactly the fixed native `fixedCutoff`. The source reads actual
`denZ (A.gram P b k) U (A.loom k)`, not an invented substitute
startup. The paid guard is provided by `a.can.cape` of that same Bon.
These source templates do not by themselves certify the global
reselected existence/convergence (the earlier reach/move ports
must compile and connect) or that downstream native marked
coefficient transport already covers all literal marks.

The final finite-smearing interface
`selected_reference_lattice_correlation` is now explicit as well. It
uses the exact target ordered renormalized mark `literalWordAt`, the
existing `Tame` linear/multiplicative source lemmas and the identical
`latticeField` definitions (−6 bilinear subtraction; original fine
plaquette scalar for strength). Summing the individual exact normalized
reads with the literal `a^(4*p)`, `position` and test function gives
the declared `Paper.latticeCorrelation` at the actual selected β.
This is a finite top source receiver, not a statement that the native
RG transport and continuum Ward reconstruction already apply to all
of these marks. Coincident sites are not omitted or independently
renormalized in this identity.
