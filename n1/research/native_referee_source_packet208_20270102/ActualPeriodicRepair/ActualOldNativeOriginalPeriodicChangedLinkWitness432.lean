import ActualOldNativeOriginalPeriodicWeakCellRaw432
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

/-- Two actual physical sites in the same positive axial box differ
by their two true integer digit vectors; each individual coordinate
difference is at most the box side, including wraps. -/
theorem actualRepairBoxSitesSameBall432(P:ℕ)(root:ActualFiniteSU2OverlapU01.Site n)
    (a b:ActualOldNativeWeakRectangleDigits432 P):
    toNativeSite (actualOldNativeWeakRectangleSite432 P root b)∈
      actualSiteBall P (toNativeSite (actualOldNativeWeakRectangleSite432 P root a)):=by
  let d:Index:=fun j=>((b j).val:ℤ)-((a j).val:ℤ)
  have hd:∀j,|d j|≤(P:ℤ):=by
    intro j
    have ha: (a j).val≤P:=Nat.le_of_lt_succ (a j).isLt
    have hb: (b j).val≤P:=Nat.le_of_lt_succ (b j).isLt
    dsimp [d]
    exact abs_le.mpr ⟨by omega,by omega⟩
  have he:torusShift (toNativeSite (actualOldNativeWeakRectangleSite432 P root a)) d=
      toNativeSite (actualOldNativeWeakRectangleSite432 P root b):=by
    funext j
    change actualOldNativeCoord432 (actualOldNativeWeakRectangleSite432 P root a) j+
      (d j:ZMod n)=actualOldNativeCoord432 (actualOldNativeWeakRectangleSite432 P root b) j
    simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
      actualOldNativeCoordEndSigned432,canonicalRoute_net,Int.cast_natCast,d,Int.cast_sub]
    abel
  rw [←he]
  exact shiftInBall P _ d hd

variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "PCell" => ActualPeriodicCell432 r a originalCubes

/-- Actual raw replacement at a true stored link produces a genuine
raw strong-plaquette witness in a physical box with at most
(8H+3)^4 site anchors, independently of period. It is a deterministic
implication, not independence or a probability estimate. -/
theorem actualRepairChangedLinkStrongWitness432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:4*H+1<n)(U:ActualFiniteSU2OverlapU01.Config n)(e:ActualFiniteSU2OverlapU01.Link n)
    (T A:ℝ)(hT:0≤T)(hSmall:6*T*(4*H+1)≤A)
    (R:ℕ→ℝ)(rank:PCell→ℕ)(net:PCell→List (ActualFiniteSU2OverlapU01.Site n→SU2))(K:ℕ)
    (hChange:generatedReference (actualPeriodicCellComplex432 r a originalCubes G) U A R rank net K e≠U e):
    ∃x:ActualFiniteSU2OverlapU01.Site n, toNativeSite x∈actualSiteBall (4*H+1) (toNativeSite e.1) ∧
      ∃ i j:Fin 4,T<chord (plaquetteGroup U x i j):=by
  classical
  let C:=actualPeriodicCellComplex432 r a originalCubes G
  let c:=C.owns e
  let root:=actualRepairCellWeakBoxRoot432 r a originalCubes c
  have hM:periodicRectContains432 c.val (actualStoredLinkMid432 e):=
    (Finset.mem_filter.mp (C.ownedMem e)).2
  obtain ⟨b0,hb0,hj⟩:=actualRepairCellBoxEdge432 r a originalCubes c e hM
  by_contra! h
  apply hChange
  apply actualRepairWeakOwnerRawUnchanged432 r a originalCubes G hlarge U e T A hT hSmall R rank net K
  intro b i j
  apply h (actualOldNativeWeakRectangleSite432 (4*H+1) root b) ?_ i j
  have hh:=actualRepairBoxSitesSameBall432 (4*H+1) root b0 b
  rw [show actualOldNativeWeakRectangleSite432 (4*H+1) root b0=e.1 from hb0] at hh
  exact hh

#print axioms actualRepairBoxSitesSameBall432
#print axioms actualRepairChangedLinkStrongWitness432
end
end XuGap.ActualRepairRectCuts432
