import Step05ActualOriginalAxialSwap432
import Step05ActualFirstLiteralNoSeedMidPair432

/-! Four actual physical hard-fine plaquettes bound one actual MID
plaquette. The four swaps are literal ordered positive stored-link
products on one common physical lift. This is the deterministic
factor4 consumed by corrected same-X no-seed MID clipping. -/
noncomputable section
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualFiniteSU2OverlapU01
  ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
variable {n:ℕ}[NeZero n]

theorem actualHardTwoSquareFourSwaps432(V:Config n)(x:Index)(j i:Fin 4)
    (τ:ℝ)(hτ:0≤τ)
    (h0:chord (plaquetteGroup V (actualPhysicalMeshSite432 x) j i)≤τ)
    (hJ:chord (plaquetteGroup V (actualPhysicalMeshSite432 (x+actualAxisUnit432 j)) j i)≤τ)
    (hI:chord (plaquetteGroup V (actualPhysicalMeshSite432 (x+actualAxisUnit432 i)) j i)≤τ)
    (hIJ:chord (plaquetteGroup V (actualPhysicalMeshSite432 (x+actualAxisUnit432 i+actualAxisUnit432 j)) j i)≤τ):
    chord (actualAxialPathProduct432 V x [j,j,i,i]*
      (actualAxialPathProduct432 V x [i,i,j,j])⁻¹)≤4*τ:=by
  let P0:=actualAxialPathProduct432 V x [j,j,i,i]
  let P1:=actualAxialPathProduct432 V x [j,i,j,i]
  let P2:=actualAxialPathProduct432 V x [i,j,j,i]
  let P3:=actualAxialPathProduct432 V x [i,j,i,j]
  let P4:=actualAxialPathProduct432 V x [i,i,j,j]
  have e01:chord (P0*P1⁻¹)≤τ:=by
    change chord (actualAxialPathProduct432 V x ([j]++[j,i,i])*
      (actualAxialPathProduct432 V x ([j]++[i,j,i]))⁻¹)≤τ
    rw [actualAxialPrefixChord432]
    simpa [actualAxialPathEnd432,actualAxialSwapChord432] using hJ
  have e12:chord (P1*P2⁻¹)≤τ:=by
    dsimp [P1,P2]
    rw [actualAxialSwapChord432]
    exact h0
  have e23:chord (P2*P3⁻¹)≤τ:=by
    change chord (actualAxialPathProduct432 V x ([i,j]++[j,i])*
      (actualAxialPathProduct432 V x ([i,j]++[i,j]))⁻¹)≤τ
    rw [actualAxialPrefixChord432]
    simpa [actualAxialPathEnd432,actualAxialSwapChord432] using hIJ
  have e34:chord (P3*P4⁻¹)≤τ:=by
    change chord (actualAxialPathProduct432 V x ([i]++[j,i,j])*
      (actualAxialPathProduct432 V x ([i]++[i,j,j]))⁻¹)≤τ
    rw [actualAxialPrefixChord432]
    simpa [actualAxialPathEnd432,actualAxialSwapChord432] using hI
  have he:P0*P4⁻¹=(P0*P1⁻¹)*(P1*P2⁻¹)*(P2*P3⁻¹)*(P3*P4⁻¹):=by group
  change chord (P0*P4⁻¹)≤_
  rw [he]
  have h1:=nativeChordMul (P0*P1⁻¹) (P1*P2⁻¹)
  have h2:=nativeChordMul ((P0*P1⁻¹)*(P1*P2⁻¹)) (P2*P3⁻¹)
  have h3:=nativeChordMul ((P0*P1⁻¹)*(P1*P2⁻¹)*(P2*P3⁻¹)) (P3*P4⁻¹)
  linarith

end XuGap.ActualRepairRectCuts432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairRectCuts432
variable {N:ℕ+}{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Exact raw MID link is the ordered product of its TWO true raw
hard-fine physical halves. Native→Paper ownerLink and sourceLink
are the actual multiplicative group equivalence, not a new field.
This algebraic source uses original rawMID definition, independently
of the corrected clipping choice. -/
theorem actualFirstRawMidOrderedHalves432
    (A:ActualFirstHeldPhysicalCoordinates N I R)(cutF:Paper.Lattice N)
    (z:A.used→ℝ)(l:Link N.val):
    A.rawMID cutF z l=
      A.rawNative z (ActualFirstHeldPhysicalCoordinates.actualFirstRawMidFirstHalf432 A cutF l)*
      A.rawNative z (ActualFirstHeldPhysicalCoordinates.actualFirstRawMidSecondHalf432 A cutF l):=by
  unfold ActualFirstHeldPhysicalCoordinates.rawMID ActualFirstHeldPhysicalCoordinates.rawFine
  unfold sourceConfig Paper.fermionLinks actualNativeFieldToPaper
  change sourceLink
      (HeldHaar.ownerLink (A.rawNative z (ActualFirstHeldPhysicalCoordinates.actualFirstRawMidFirstHalf432 A cutF l))*
       HeldHaar.ownerLink (A.rawNative z (ActualFirstHeldPhysicalCoordinates.actualFirstRawMidSecondHalf432 A cutF l)))=_
  rw [show ∀u v:SU2,sourceLink (HeldHaar.ownerLink u*HeldHaar.ownerLink v)=u*v from
    fun u v=>by
      change HeldHaar.ownerSourceMulEquiv (HeldHaar.ownerLink u*HeldHaar.ownerLink v)=_
      rw [map_mul,show HeldHaar.ownerSourceMulEquiv (HeldHaar.ownerLink u)=u from
        HeldHaar.ownerSourceMulEquiv.right_inv u,show HeldHaar.ownerSourceMulEquiv (HeldHaar.ownerLink v)=v from
        HeldHaar.ownerSourceMulEquiv.right_inv v]]

/-- This last exact receptor isolates ONLY the raw hard-two path
registration, not a plaquette estimate. Once actual MID square
relative product is rewritten as the two physical 4-edge walks,
the factor4 is the proved literal four swaps above. The reindex
proof uses fineSite and actual siteEquiv advance, separate native
source. -/
theorem actualFirstRawMidPlaquetteBoundFromPath432
    (A:ActualFirstHeldPhysicalCoordinates N I R)(cutF:Paper.Lattice N)(z:A.used→ℝ)
    (p:Site N.val)(j i:Fin 4)(x:XuGap.ActualNativeFaceSelectorBall851.Index)(τ:ℝ)(hτ:0≤τ)
    (hPath:plaquetteGroup (A.rawMID cutF z) p j i=
      actualAxialPathProduct432 (A.rawNative z) x [j,j,i,i]*
      (actualAxialPathProduct432 (A.rawNative z) x [i,i,j,j])⁻¹)
    (h0:chord (plaquetteGroup (A.rawNative z) (actualPhysicalMeshSite432 x) j i)≤τ)
    (hJ:chord (plaquetteGroup (A.rawNative z) (actualPhysicalMeshSite432 (x+actualAxisUnit432 j)) j i)≤τ)
    (hI:chord (plaquetteGroup (A.rawNative z) (actualPhysicalMeshSite432 (x+actualAxisUnit432 i)) j i)≤τ)
    (hIJ:chord (plaquetteGroup (A.rawNative z) (actualPhysicalMeshSite432 (x+actualAxisUnit432 i+actualAxisUnit432 j)) j i)≤τ):
    chord (plaquetteGroup (A.rawMID cutF z) p j i)≤4*τ:=by
  rw [hPath]
  exact actualHardTwoSquareFourSwaps432 (A.rawNative z) x j i τ hτ h0 hJ hI hIJ

/-- Doubling on the true shifted Paper torus carries a MID advance
to two hard-fine advances, including the wrap case. The physical
cut translation is already paid by exact advance_equal. -/
theorem actualPaperFineSiteAdvance432 (hN:1<N.val)(p:Paper.Lattice N)(i:Fin 4):
    Paper.fineSite (p+Paper.unitStep i)=
      Paper.fineSite p+Paper.unitStep i+Paper.unitStep i:=by
  funext j
  by_cases hij:j=i
  · subst j
    have hp:(p i).val<N.val:=ZMod.val_lt _
    have hval:((p+Paper.unitStep i) i).val=((p i).val+1)%N.val:=by
      simp [Paper.unitStep,Pi.add_apply,ZMod.val_add,ZMod.val_one'' (by omega : N.val ≠ 1)]
    simp only [Paper.fineSite,Pi.add_apply,hval,Paper.unitStep,Pi.single_eq_same]
    by_cases hwrap:(p i).val+1=N.val
    · rw [hwrap,Nat.mod_self]
      push_cast
      have hn:((N.val:ℕ):ZMod (N*2:ℕ+).val)*2=0:=by
        rw [←Nat.cast_mul]
        change ((N.val*2:ℕ):ZMod (N*2:ℕ+).val)=0
        exact ZMod.natCast_self _
      have hpcast:((p i).val:ZMod (N*2:ℕ+).val)+1=N.val:=by
        simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun q:ℕ => (q:ZMod (N*2:ℕ+).val)) hwrap
      linear_combination 2*hpcast-hn
    · rw [Nat.mod_eq_of_lt (by omega)]
      push_cast
      ring
  · simp [Paper.fineSite,Paper.unitStep,Pi.add_apply,hij]

/-- Exact true hard-fine root of the original raw MID field. -/
def actualFirstMidFineRoot432 (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutF:Paper.Lattice N)(p:Site N.val):Site (N*2).val:=
  (siteEquiv (N*2) A.cut).symm (Paper.fineSite (siteEquiv N cutF p))

theorem actualFirstMidFineRootAdvance432 (hN:1<N.val) (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutF:Paper.Lattice N)(p:Site N.val)(i:Fin 4):
    actualFirstMidFineRoot432 A cutF (advance p i)=
      advance (advance (actualFirstMidFineRoot432 A cutF p) i) i:=by
  apply (siteEquiv (N*2) A.cut).injective
  simp only [actualFirstMidFineRoot432,Equiv.apply_symm_apply,advance_equal]
  rw [actualPaperFineSiteAdvance432 hN]

theorem actualFirstMidFineHalvesAtRoot432 (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutF:Paper.Lattice N)(p:Site N.val)(i:Fin 4):
    ActualFirstHeldPhysicalCoordinates.actualFirstRawMidFirstHalf432 A cutF (p,i)=
      (actualFirstMidFineRoot432 A cutF p,i) ∧
    ActualFirstHeldPhysicalCoordinates.actualFirstRawMidSecondHalf432 A cutF (p,i)=
      (advance (actualFirstMidFineRoot432 A cutF p) i,i):=by
  constructor
  · rfl
  · congr 1
    apply (siteEquiv (N*2) A.cut).injective
    simp [ActualFirstHeldPhysicalCoordinates.actualFirstRawMidSecondHalf432,
      actualFirstMidFineRoot432,advance_equal]

/-- Both true MID routes are the corresponding literal four-edge
physical routes. No approximation or independent gauge field. -/
theorem actualFirstRawMidPlaquetteExactPath432
    (hN:1<N.val)(A:ActualFirstHeldPhysicalCoordinates N I R)(cutF:Paper.Lattice N)(z:A.used→ℝ)
    (p:Site N.val)(j i:Fin 4)
    (x:XuGap.ActualNativeFaceSelectorBall851.Index)
    (hx:actualPhysicalMeshSite432 x=actualFirstMidFineRoot432 A cutF p):
    plaquetteGroup (A.rawMID cutF z) p j i=
      actualAxialPathProduct432 (A.rawNative z) x [j,j,i,i]*
      (actualAxialPathProduct432 (A.rawNative z) x [i,i,j,j])⁻¹:=by
  unfold plaquetteGroup
  rw [actualFirstRawMidOrderedHalves432,actualFirstRawMidOrderedHalves432,
    actualFirstRawMidOrderedHalves432,actualFirstRawMidOrderedHalves432]
  simp only [(actualFirstMidFineHalvesAtRoot432 A cutF p j).1,
    (actualFirstMidFineHalvesAtRoot432 A cutF p j).2,
    (actualFirstMidFineHalvesAtRoot432 A cutF p i).1,
    (actualFirstMidFineHalvesAtRoot432 A cutF p i).2,
    (actualFirstMidFineHalvesAtRoot432 A cutF (advance p j) i).1,
    (actualFirstMidFineHalvesAtRoot432 A cutF (advance p j) i).2,
    (actualFirstMidFineHalvesAtRoot432 A cutF (advance p i) j).1,
    (actualFirstMidFineHalvesAtRoot432 A cutF (advance p i) j).2,
    actualFirstMidFineRootAdvance432 hN,actualAxialPathProduct432,
    actualPhysicalMeshAdvance432,hx]
  group

/-- Canonical integer lift of the selected actual physical root.
The source projection theorem is for the true original torus. -/
def actualFirstMidFineRootLift432 (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutF:Paper.Lattice N)(p:Site N.val):XuGap.ActualNativeFaceSelectorBall851.Index:=
  actualSiteLift432 (toNativeSite (actualFirstMidFineRoot432 A cutF p))

theorem actualFirstMidFineLiftRoundTrip432 (A:ActualFirstHeldPhysicalCoordinates N I R)
    (cutF:Paper.Lattice N)(p:Site N.val):
    actualPhysicalMeshSite432 (actualFirstMidFineRootLift432 A cutF p)=
      actualFirstMidFineRoot432 A cutF p:=by
  apply XuGap.ActualReplicaPlaquette851.siteCoordInjective
  intro j
  unfold actualPhysicalMeshSite432
  rw [XuGap.ActualReplicaPlaquette851.fromNativeSiteCoord]
  change ((actualFirstMidFineRootLift432 A cutF p j:ℤ):ZMod (N*2:ℕ+).val)=_
  unfold actualFirstMidFineRootLift432
  simpa [toNativeSite] using congrFun
    (actualSiteLiftProjection432 (toNativeSite (actualFirstMidFineRoot432 A cutF p))) j

/-- Fully registered corrected first raw MID curvature bound, on the
actual selected four physical fine plaquettes. This supplies factor4
in the original same-tree local predictor estimate; does not prove
the actual discrepancy cap or the full normalized marked rate. -/
theorem actualFirstRawMidPlaquetteFour432
    (hN:1<N.val)(A:ActualFirstHeldPhysicalCoordinates N I R)(cutF:Paper.Lattice N)
    (z:A.used→ℝ)(p:Site N.val)(j i:Fin 4)(τ:ℝ)(hτ:0≤τ)
    (h0:chord (plaquetteGroup (A.rawNative z)
      (actualFirstMidFineRoot432 A cutF p) j i)≤τ)
    (hJ:chord (plaquetteGroup (A.rawNative z)
      (advance (actualFirstMidFineRoot432 A cutF p) j) j i)≤τ)
    (hI:chord (plaquetteGroup (A.rawNative z)
      (advance (actualFirstMidFineRoot432 A cutF p) i) j i)≤τ)
    (hIJ:chord (plaquetteGroup (A.rawNative z)
      (advance (advance (actualFirstMidFineRoot432 A cutF p) i) j) j i)≤τ):
    chord (plaquetteGroup (A.rawMID cutF z) p j i)≤4*τ:=by
  let x:=actualFirstMidFineRootLift432 A cutF p
  have hx:=actualFirstMidFineLiftRoundTrip432 A cutF p
  exact actualFirstRawMidPlaquetteBoundFromPath432 A cutF z p j i x τ hτ
    (actualFirstRawMidPlaquetteExactPath432 hN A cutF z p j i x hx)
    (by simpa [x,hx] using h0)
    (by simpa only [actualPhysicalMeshAdvance432,x,hx] using hJ)
    (by simpa only [actualPhysicalMeshAdvance432,x,hx] using hI)
    (by simpa only [actualPhysicalMeshAdvance432,x,hx] using hIJ)

end Step17Source.Occupied.Marked
