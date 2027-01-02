
import Step05ActualOriginalOrderedOrientedNet432
import ActualOldNativeOriginalMeshLift432
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
 ActualGeneratedSeedGeometry851 ActualReplicaPlaquette851 ActualReplicaParent851
noncomputable section
variable {n:ℕ}[NeZero n]{H:ℕ}
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualPeriodicCellSitesCard432(P:PeriodicRect432 n H):
    (actualPeriodicCellSites432 P).card≤(4*H+1)^4:=by
  classical
  have he:actualPeriodicCellSites432 P=
      (actualRepairIntegerVertices432 (standardRectLift432 P)).image (nativeDisplacement (n:=n)):=by
    ext x
    constructor
    · intro hx
      obtain ⟨q,_,hq⟩:=Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨rectSiteIndex (standardRectLift432 P) q,?_,hq⟩
      apply (actualRepairIntegerVerticesMem432 _ _).mpr
      intro j
      exact Finset.mem_Icc.mp (q j).property
    · intro hx
      obtain ⟨z,hz,hx⟩:=Finset.mem_image.mp hx
      have hh:integralContains432 (standardRectLift432 P) z:=
        (actualRepairIntegerVerticesMem432 _ _).mp hz
      let q:RectSites (standardRectLift432 P):=fun j=>⟨z j,Finset.mem_Icc.mpr (hh j)⟩
      exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hx⟩
  rw [he]
  exact Finset.card_image_le.trans (actualRepairIntegerVerticesCard432 _ H (fun j=>standardWidthBound432 P j))

/-- Exact number of entries in the original ORDERED reference list,
including any repetitions preserved by map. No evaluation of passing
test or deletion of failing candidate changes this count. -/
theorem actualOriginalOrientedNetLength432(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:PeriodicRect432 n H)(S:Finset (Site n))(s:Finset Gauge):
    (actualOriginalOrientedNet432 r a P S s).length=s.card^S.card:=by
  classical
  unfold actualOriginalOrientedNet432 actualOrderedReferenceAssignments432
  rw [List.length_map,List.length_ofFn,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
  unfold actualOrientedFrameKeys432
  rw [Finset.card_image_of_injective _ (actualCellKeyInjective432 r a P)]

variable (r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (original:Finset (PeriodicRect432 n H))

/-- Actual complete candidate search cardinal bounded before period
by the original fixed compact net and actual cell radius. -/
theorem actualOriginalOrderedCellNetLength432(s:Finset Gauge)(hs:s.Nonempty)
    (c:ActualPeriodicCell432 r a original):
    (actualOriginalPhysicalOrderedCellNet432 r a original s c).length≤
      s.card^((4*H+1)^4):=by
  unfold actualOriginalPhysicalOrderedCellNet432
  rw [List.length_map,actualOriginalOrientedNetLength432]
  exact Nat.pow_le_pow_right (Finset.card_pos.mpr hs) (actualPeriodicCellSitesCard432 c.val)

#print axioms actualPeriodicCellSitesCard432
#print axioms actualOriginalOrientedNetLength432
#print axioms actualOriginalOrderedCellNetLength432
end
end XuGap.ActualRepairRectCuts432
