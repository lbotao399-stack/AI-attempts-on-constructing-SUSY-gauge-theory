
import Step05ActualOriginalPhysicalBoundaryMesh432
import ActualOldNativeOriginalMeshFromLifted432
import ActualOldNativeOriginalRepairGeomFromMeshes432
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851 ActualNativeCurvatureChord851
 ActualGeneratedSeedGeometry851 ActualReplicaPlaquette851 ActualReplicaParent851
 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
 ActualFiniteSU2OverlapU01 ActualRepairCompactAngle851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

/-- Same literal physical projection used in old native periodic mesh. -/
theorem actualRepairMeshPhysicalOld432(x:Index):
    actualRepairMeshPhysical432 (n:=n) x=actualPhysicalMeshSite432 (n:=n) x:=rfl

theorem actualRepairAxisUnitOld432(i:Fin 4):
    actualRepairAxisUnit432 i=actualAxisUnit432 i:=by
  funext j
  by_cases h:j=i
  · subst j
    simp [actualRepairAxisUnit432,actualAxisUnit432]
  · simp [actualRepairAxisUnit432,actualAxisUnit432,h,Ne.symm h]

theorem actualRepairShiftedVertexProjection432(x:ActualFiniteSU2OverlapU01.Site n)(k:Index):
    actualRepairMeshPhysical432 (n:=n) (actualSiteLift432 (toNativeSite x)-periodShiftVector432 n k)=x:=by
  rw [actualRepairMeshPhysicalOld432]
  have hp:toNativeSite (actualPhysicalMeshSite432 (n:=n)
      (actualSiteLift432 (toNativeSite x)-periodShiftVector432 n k))=toNativeSite x:=by
    rw [actualPhysicalMeshSiteNative432]
    funext j
    have hh:=congrFun (actualSiteLiftProjection432 (toNativeSite x)) j
    change ((actualSiteLift432 (toNativeSite x) j:ℤ):ZMod n)=toNativeSite x j at hh
    simp [nativeDisplacement,Pi.sub_apply,periodShiftVector432,Int.cast_sub,Int.cast_mul,hh]
  calc
    _=fromNativeSite (toNativeSite (actualPhysicalMeshSite432 (n:=n) (actualSiteLift432 (toNativeSite x)-periodShiftVector432 n k))):=(actualFromToSite432 _).symm
    _=fromNativeSite (toNativeSite x):=congrArg fromNativeSite hp
    _=x:=actualFromToSite432 x

theorem actualRepairVertexLiftIff432 {H:ℕ}(P:PeriodicRect432 n H)
    (x:ActualFiniteSU2OverlapU01.Site n):
    periodicRectContains432 P (actualPhysicalVertexPoint432 x)↔
    ∃z:Index,integralContains432 (standardRectLift432 P) z∧actualRepairMeshPhysical432 z=x:=by
  constructor
  · intro hx
    obtain ⟨k,hk⟩:=hx
    let z:=actualSiteLift432 (toNativeSite x)-periodShiftVector432 n k
    refine ⟨z,?_,actualRepairShiftedVertexProjection432 x k⟩
    intro j
    have hh:=hk j
    simp only [shiftRect432,actualPhysicalVertexPoint432,Int.cast_add] at hh
    have h1:((standardRectLift432 P).lo j:ℚ)≤(z j:ℚ):=by
      simp only [z,Pi.sub_apply,Int.cast_sub];linarith [hh.1]
    have h2:(z j:ℚ)≤(standardRectLift432 P).hi j:=by
      simp only [z,Pi.sub_apply,Int.cast_sub];linarith [hh.2]
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  · rintro ⟨z,hz,hx⟩
    rw [←hx,actualRepairMeshPhysicalOld432]
    exact actualPhysicalMeshContains432 P z hz

theorem actualRepairClosureEdgeLift432 {H:ℕ}(P:PeriodicRect432 n H)
    (e:ActualFiniteSU2OverlapU01.Link n)
    (he:periodicRectContains432 P (actualStoredLinkMid432 e)):
    ∃z:Index,integralContains432 (standardRectLift432 P) z∧
      integralContains432 (standardRectLift432 P) (z+actualRepairAxisUnit432 e.2)∧
      actualRepairMeshPhysical432 z=e.1 ∧
      actualRepairMeshPhysical432 (z+actualRepairAxisUnit432 e.2)=ActualFiniteSU2OverlapU01.advance e.1 e.2:=by
  obtain ⟨k,hk⟩:=he
  let z:=actualSiteLift432 (toNativeSite e.1)-periodShiftVector432 n k
  have hm:contains (standardRectLift432 P) (actualLiftedLinkMid432 z e.2):=by
    intro j
    have hh:=hk j
    simp only [shiftRect432,actualStoredLinkMid432,Int.cast_add] at hh
    simp only [actualLiftedLinkMid432,z,Pi.sub_apply,Int.cast_sub]
    constructor <;> linarith [hh.1,hh.2]
  obtain ⟨hz,hz'⟩:=actualLiftedLinkWhole432 (standardRectLift432 P) z e.2 hm
  have hp:actualRepairMeshPhysical432 z=e.1:=actualRepairShiftedVertexProjection432 e.1 k
  refine ⟨z,?_,?_,hp,?_⟩
  · intro j
    have hh:=hz j
    change ((standardRectLift432 P).lo j:ℚ)≤(z j:ℚ)∧(z j:ℚ)≤((standardRectLift432 P).hi j:ℚ) at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · rw [actualRepairAxisUnitOld432]
    intro j
    have hh:=hz' j
    change ((standardRectLift432 P).lo j:ℚ)≤((z+actualAxisUnit432 e.2) j:ℤ)∧(((z+actualAxisUnit432 e.2) j:ℤ):ℚ)≤((standardRectLift432 P).hi j:ℚ) at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  · rw [actualRepairAxisUnitOld432,actualRepairMeshPhysicalOld432,actualPhysicalMeshAdvance432,←actualRepairMeshPhysicalOld432,hp]

variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "PCell" => ActualPeriodicCell432 r a originalCubes

def actualRepairPeriodicVerts432(c:PCell):Set (ActualFiniteSU2OverlapU01.Site n):=
  {x|periodicRectContains432 c.val (actualPhysicalVertexPoint432 x)}

theorem actualRepairPeriodicInteriorOwner432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)(c:PCell)(z:Index)
    (hz:relInterior (standardRectLift432 c.val) (fun j=>(z j:ℚ))):
    actualVertexOwner432 r a originalCubes G (actualRepairMeshPhysical432 z)=c:=by
  rw [actualRepairMeshPhysicalOld432]
  have h0:periodicRectInterior432 c.val (fun j=>(z j:ℚ)):=⟨0,by simpa [shiftRect432,periodShiftVector432] using hz⟩
  obtain ⟨k,hk⟩:=actualPhysicalMeshSitePeriod432 (n:=n) z
  have hV:actualPhysicalVertexPoint432 (actualPhysicalMeshSite432 (n:=n) z)=
      periodicPointShift432 n (fun j=>(z j:ℚ)) k:=by
    unfold actualPhysicalVertexPoint432 periodicPointShift432
    rw [hk]
    funext j
    simp [Pi.add_apply,Int.cast_add]
  have hI:periodicRectInterior432 c.val (actualPhysicalVertexPoint432 (actualPhysicalMeshSite432 (n:=n) z)):=by
    rw [hV]
    exact periodicInteriorShift432 c.val _ k h0
  exact (G.owner _).unique
    (actualCellOfPointInterior432 r a originalCubes G _) hI

/-- All finite geometry receipts for actual original retained periodic cell,
with actual midpoint owner, period seam and exact vertex owner. -/
def actualRepairPeriodicOneMesh432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)(hlarge:8*H<n)(c:PCell):
    ActualRepairOneMesh432 (actualPeriodicCellComplex432 r a originalCubes G)
      (actualVertexOwner432 r a originalCubes G) (actualRepairPeriodicVerts432 r a originalCubes)
      c (standardRectLift432 c.val):=by
  classical
  apply actualRepairOneMeshFromLifted432
  · intro j
    have hh:=standardWidthBound432 c.val j
    have hN:(4*H:ℤ)<n:=by exact_mod_cast (show 4*H<n by omega)
    exact hh.trans_lt hN
  · exact actualRepairVertexLiftIff432 c.val
  · exact actualRepairPeriodicInteriorOwner432 r a originalCubes G c
  · intro e he
    exact actualRepairClosureEdgeLift432 c.val e (Finset.mem_filter.mp he).2
  · intro j b z i hx hy
    rw [actualRepairAxisUnitOld432] at hy ⊢
    have hh:=actualPhysicalSameFacetBoundaryEdge432 r a originalCubes G hlarge c z i j b hx hy
    have hAdv:=actualPhysicalMeshAdvance432 (n:=n) z i
    exact ⟨by simpa only [actualRepairMeshPhysicalOld432] using hh.1,
      by simpa only [actualRepairMeshPhysicalOld432] using hh.2,
      by simpa only [actualRepairMeshPhysicalOld432] using hAdv.symm⟩

theorem actualRepairPeriodicVertexRank432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)(c:PCell)
    (x:ActualFiniteSU2OverlapU01.Site n)(hx:x∈actualRepairPeriodicVerts432 r a originalCubes c):
    actualPeriodicDimensionRank432 r a originalCubes (actualVertexOwner432 r a originalCubes G x)≤
      actualPeriodicDimensionRank432 r a originalCubes c:=by
  by_cases ho:actualVertexOwner432 r a originalCubes G x=c
  · simp [ho]
  · exact ((actualVertexOwnerContained432 r a originalCubes G c x hx).2 ho).le

theorem actualRepairPeriodicVertexStrict432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)(c:PCell)
    (x:ActualFiniteSU2OverlapU01.Site n)(hx:x∈actualRepairPeriodicVerts432 r a originalCubes c)
    (ho:actualVertexOwner432 r a originalCubes G x≠c):
    actualPeriodicDimensionRank432 r a originalCubes (actualVertexOwner432 r a originalCubes G x)<
      actualPeriodicDimensionRank432 r a originalCubes c:=
  (actualVertexOwnerContained432 r a originalCubes G c x hx).2 ho

theorem actualRepairPeriodicPhysicalNetApprox432(s:Finset SU2)(ε:ℝ)
    (hnet:∀ u:SU2,∃v∈s,chord (u*v⁻¹)≤ε)(c:PCell)
    (g:ActualFiniteSU2OverlapU01.Site n → SU2):
    ∃f∈actualOriginalPhysicalOrderedCellNet432 r a originalCubes s c,
      ∀ x∈actualRepairPeriodicVerts432 r a originalCubes c,chord (g x*(f x)⁻¹)≤ε:=by
  classical
  obtain ⟨f,hf,hApprox⟩:=actualOriginalOrientedNetApprox432 r a c.val
    (actualPeriodicCellSites432 c.val) s ε hnet (fun x=>g (fromNativeSite x))
  let F:ActualFiniteSU2OverlapU01.Site n → SU2:=fun x=>f (toNativeSite x)
  refine ⟨F,List.mem_map.mpr ⟨f,hf,rfl⟩,?_⟩
  intro x hx
  obtain ⟨z,hz,hP⟩:=(actualRepairVertexLiftIff432 c.val x).mp hx
  have hNative:toNativeSite x=nativeDisplacement z:=by
    rw [←hP,actualRepairMeshPhysicalOld432,actualPhysicalMeshSiteNative432]
  let q:RectSites (standardRectLift432 c.val):=fun j=>⟨z j,Finset.mem_Icc.mpr (hz j)⟩
  have hMem:toNativeSite x∈actualPeriodicCellSites432 c.val:=by
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,hNative.symm⟩
  simpa only [actualFromToSite432] using hApprox (toNativeSite x) hMem

#print axioms actualRepairPeriodicOneMesh432
#print axioms actualRepairPeriodicPhysicalNetApprox432
end
end XuGap.ActualRepairRectCuts432
