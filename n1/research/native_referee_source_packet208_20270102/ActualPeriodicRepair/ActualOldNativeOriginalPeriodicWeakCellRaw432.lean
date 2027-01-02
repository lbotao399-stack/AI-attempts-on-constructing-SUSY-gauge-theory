import Step05ActualOriginalPeriodicCellComplexBinding432
import ActualOldNativeCommonRectangleGauge432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
 ActualGeneratedSeedGeometry851 ActualReplicaParent851 ActualReplicaPlaquette851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851 ActualRepairReferenceGenerated851
 ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualU1GaugeAdmissionU01
 ActualRepairedGaugeFrame851 ActualNativeCanonicalLiftPath851
 ActualNativeSignedRootedPredictor851
open Step17Source.Occupied.Marked
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "PCell" => ActualPeriodicCell432 r a originalCubes

/-- A true cell's positive axial box is fixed geometrically, with
side 4H+1; no use of generated repaired field in the raw weak test. -/
def actualRepairCellWeakBoxRoot432(c:PCell):ActualFiniteSU2OverlapU01.Site n:=
  fromNativeSite (nativeDisplacement (standardRectLift432 c.val).lo)

theorem actualRepairCellBoxEdge432(c:PCell)(e:ActualFiniteSU2OverlapU01.Link n)
    (he:periodicRectContains432 c.val (actualStoredLinkMid432 e)):
    ∃b:ActualOldNativeWeakRectangleDigits432 (4*H+1),
      actualOldNativeWeakRectangleSite432 (4*H+1)
        (actualRepairCellWeakBoxRoot432 r a originalCubes c) b=e.1 ∧
      (b e.2).val<4*H+1:=by
  obtain ⟨k,hk⟩:=he
  let P:=standardRectLift432 c.val
  let z:=actualSiteLift432 (toNativeSite e.1)-periodShiftVector432 n k
  have hMid:contains P (actualLiftedLinkMid432 z e.2):=by
    intro j
    have hh:=hk j
    simp only [shiftRect432,actualStoredLinkMid432,Int.cast_add] at hh
    simp only [actualLiftedLinkMid432,z,Pi.sub_apply,Int.cast_sub]
    constructor <;> linarith [hh.1,hh.2]
  obtain ⟨hzq,hz'q⟩:=actualLiftedLinkWhole432 P z e.2 hMid
  have hz:∀j,P.lo j≤z j∧z j≤P.hi j:=by
    intro j
    have hh:=hzq j
    change (P.lo j:ℚ)≤(z j:ℚ)∧(z j:ℚ)≤(P.hi j:ℚ) at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  have hp: nativeDisplacement (n:=n) z=toNativeSite e.1:=by
    funext j
    have hh:=congrFun (actualSiteLiftProjection432 (toNativeSite e.1)) j
    change ((actualSiteLift432 (toNativeSite e.1) j:ℤ):ZMod n)=toNativeSite e.1 j at hh
    simp [z,nativeDisplacement,Pi.sub_apply,periodShiftVector432,Int.cast_sub,Int.cast_mul,hh]
  have hB:∀j,0≤z j-P.lo j ∧ z j-P.lo j≤(4*H:ℤ):=by
    intro j
    exact ⟨sub_nonneg.mpr (hz j).1,(sub_le_sub_right (hz j).2 _).trans (standardWidthBound432 c.val j)⟩
  let b:ActualOldNativeWeakRectangleDigits432 (4*H+1):=fun j=>
    ⟨(z j-P.lo j).toNat,by
      have hh:((z j-P.lo j).toNat:ℤ)=z j-P.lo j:=Int.toNat_of_nonneg (hB j).1
      have hu: z j-P.lo j≤(4*H:ℤ):=(hB j).2
      omega⟩
  refine ⟨b,?_,?_⟩
  · have hCoord:∀j,
      actualOldNativeCoord432 (actualOldNativeWeakRectangleSite432 (4*H+1)
        (actualRepairCellWeakBoxRoot432 r a originalCubes c) b) j=actualOldNativeCoord432 e.1 j:=by
      intro j
      rw [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
        actualOldNativeCoordEndSigned432,canonicalRoute_net]
      simp only [actualOldNativeCoord432,actualRepairCellWeakBoxRoot432,Int.cast_natCast]
      change toNativeSite (fromNativeSite (nativeDisplacement P.lo)) j+
        ((b j).val:ZMod n)=toNativeSite e.1 j
      rw [←hp]
      have hRoot:toNativeSite (fromNativeSite (nativeDisplacement (n:=n) P.lo))=
          nativeDisplacement P.lo:=by
        funext j
        fin_cases j <;> simp [toNativeSite,fromNativeSite,coord,ZMod.natCast_zmod_val]
      rw [hRoot]
      change (P.lo j:ZMod n)+((b j).val:ZMod n)=(z j:ZMod n)
      have hCast:((b j).val:ℤ)=z j-P.lo j:=Int.toNat_of_nonneg (hB j).1
      have hc:=congrArg (fun x:ℤ=>(x:ZMod n)) hCast
      simp only [Int.cast_natCast,Int.cast_sub] at hc
      rw [hc]
      abel
    exact actualOldNativeWeakSiteCoordInj432 _ _ hCoord
  · change (z e.2-P.lo e.2).toNat<4*H+1
    have hN:=Int.toNat_of_nonneg (hB e.2).1
    have hU: z e.2-P.lo e.2≤(4*H:ℤ):=(hB e.2).2
    omega

/-- The literal original raw geometry cell passes if all actual
positive axial box plaquette reads are weak. A failed cell therefore
has a genuine raw face witness, even though its selected fit is
computed through all upper-dimensional original cells. -/
theorem actualRepairCellPassFromWeakBox432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:4*H+1<n)(U:ActualFiniteSU2OverlapU01.Config n)(c:PCell)(T A:ℝ)(hT:0≤T)
    (hSmall:6*T*(4*H+1)≤A)
    (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 (4*H+1),∀i j:Fin 4,
      chord (plaquetteGroup U (actualOldNativeWeakRectangleSite432 (4*H+1)
        (actualRepairCellWeakBoxRoot432 r a originalCubes c) b) i j)≤T):
    passes (actualPeriodicCellComplex432 r a originalCubes G) U c A:=by
  classical
  refine ⟨actualOldNativeWeakRectangleGauge432 (4*H+1)
    (actualRepairCellWeakBoxRoot432 r a originalCubes c) U,?_⟩
  intro e he
  have hM:periodicRectContains432 c.val (actualStoredLinkMid432 e):=(Finset.mem_filter.mp he).2
  obtain ⟨b,hb,hj⟩:=actualRepairCellBoxEdge432 r a originalCubes c e hM
  have hh:=actualOldNativeWeakRectangleGaugeFromActualPlaquettes432 (4*H+1) hlarge
    (actualRepairCellWeakBoxRoot432 r a originalCubes c) U b e.2 hj T hT hPlaquette
  rw [hb] at hh
  have hSmall':6*T*((4*H+1:ℕ):ℝ)≤A:=by
    push_cast
    exact hSmall
  simpa [gaugeFrame] using hh.trans hSmall'

/-- No repair of any stored link owned by a weak original cell.
Exact existing generatedReferencePassingRaw is used, not a fresh
local completion or re-fitted selector. -/
theorem actualRepairWeakOwnerRawUnchanged432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:4*H+1<n)(U:ActualFiniteSU2OverlapU01.Config n)(e:ActualFiniteSU2OverlapU01.Link n)
    (T A:ℝ)(hT:0≤T)(hSmall:6*T*(4*H+1)≤A)
    (R:ℕ→ℝ)(rank:PCell→ℕ)(net:PCell→List (ActualFiniteSU2OverlapU01.Site n→SU2))(K:ℕ)
    (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 (4*H+1),∀i j:Fin 4,
      chord (plaquetteGroup U (actualOldNativeWeakRectangleSite432 (4*H+1)
        (actualRepairCellWeakBoxRoot432 r a originalCubes
          ((actualPeriodicCellComplex432 r a originalCubes G).owns e)) b) i j)≤T):
    generatedReference (actualPeriodicCellComplex432 r a originalCubes G) U A R rank net K e=U e:=by
  let C:=actualPeriodicCellComplex432 r a originalCubes G
  have hp:=actualRepairCellPassFromWeakBox432 r a originalCubes G hlarge U (C.owns e) T A hT hSmall hPlaquette
  change generatedReference C U A R rank net K e=U e
  unfold generatedReference repairedReference
  rw [if_pos hp]

#print axioms actualRepairCellBoxEdge432
#print axioms actualRepairCellPassFromWeakBox432
#print axioms actualRepairWeakOwnerRawUnchanged432
end
end XuGap.ActualRepairRectCuts432
