import Step05ActualOriginalPeriodicBoundaryFrame432
import Step05ActualOriginalOrderedOrientedNet432
import Step05ActualOriginalPeriodicStratification432

/-! Literal integer mesh of the actual retained rectangle. Exact
existing RectSites finite product, physical tuple conversion, unique
period lift inside width < n. No bounding-box substitute. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
  ActualReplicaPlaquette851 ActualGeneratedSeedGeometry851 ActualReplicaParent851
  ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]

def actualRectIntegerMesh432(P:Rect):Finset Index:=by
  classical
  exact Finset.univ.image (rectSiteIndex P)

theorem actualRectIntegerMeshMem432(P:Rect)(x:Index):
    x∈actualRectIntegerMesh432 P↔integralContains432 P x:=by
  classical
  constructor
  · intro hx
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hx
    intro j
    exact Finset.mem_Icc.mp (q j).property
  · intro hx
    let q:RectSites P:=fun j=>⟨x j,Finset.mem_Icc.mpr (hx j)⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩

def actualRectBoundaryMesh432(P:Rect):Finset Index:=by
  classical
  exact (actualRectIntegerMesh432 P).filter (actualBoundaryVertex432 P)

theorem actualRectBoundaryMeshMem432(P:Rect)(x:Index):
    x∈actualRectBoundaryMesh432 P↔actualBoundaryVertex432 P x:=by
  classical
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨j,b,hb⟩:=h
    exact Finset.mem_filter.mpr ⟨(actualRectIntegerMeshMem432 P x).2 hb.2.1,⟨j,b,hb⟩⟩

theorem actualRectBoundaryMeshNonempty432(P:Rect)(h:0<dim P):
    (actualRectBoundaryMesh432 P).Nonempty:=by
  have ha:(active P).Nonempty:=Finset.card_pos.mp h
  obtain ⟨j,hj⟩:=ha
  exact ⟨P.lo,(actualRectBoundaryMeshMem432 P P.lo).2
    ⟨j,false, hj,(fun k=>⟨le_rfl,P.ordered k⟩),rfl⟩⟩

/-- Physical tuple Site; canonical native displacement is a ZMod
coordinate function. Both conversions from actual prepared source. -/
def actualPhysicalMeshSite432(x:Index):ActualFiniteSU2OverlapU01.Site n:=
  fromNativeSite (nativeDisplacement (n:=n) x)

theorem actualPhysicalMeshSiteNative432 (x:Index):
    toNativeSite (actualPhysicalMeshSite432 (n:=n) x)=nativeDisplacement (n:=n) x:=by
  funext j
  exact fromNativeSiteCoord (nativeDisplacement x) j

theorem actualPhysicalMeshSiteInjective432 {H:ℕ}(P:PeriodicRect432 n H)
    (hlarge:8*H<n)(x y:Index)
    (hx:integralContains432 (standardRectLift432 P) x)
    (hy:integralContains432 (standardRectLift432 P) y)
    (he:actualPhysicalMeshSite432 (n:=n) x=actualPhysicalMeshSite432 (n:=n) y):x=y:=by
  have hproj:nativeDisplacement (n:=n) x=nativeDisplacement y:=by
    simpa [actualPhysicalMeshSiteNative432] using congrArg toNativeSite he
  funext j
  have hxy:(x j:ZMod n)=(y j:ZMod n):=congrFun hproj j
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxy
  have hp: (0:ℤ)<n:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hH:(4*H:ℤ)<n:=by exact_mod_cast (show 4*H<n by omega)
  have hw:=standardWidthBound432 P j
  have hxj:=hx j
  have hyj:=hy j
  have hGap:-(n:ℤ)<x j-y j∧x j-y j<(n:ℤ):=by constructor <;> omega
  by_contra hne
  have hk0:k≠0:=by intro h;rw [h,mul_zero] at hk;omega
  by_cases hpos:0<k
  · have hK:1≤k:=by omega
    have hN:(n:ℤ)≤(n:ℤ)*k:=by nlinarith [mul_le_mul_of_nonneg_left hK hp.le]
    linarith
  · have hK:k≤ -1:=by omega
    have hN:(n:ℤ)*k≤-(n:ℤ):=by
      simpa using mul_le_mul_of_nonneg_left hK hp.le
    linarith

theorem actualPhysicalMeshSitePeriod432(x:Index):
    ∃k:Index,actualSiteLift432 (toNativeSite (actualPhysicalMeshSite432 (n:=n) x))=
      x+periodShiftVector432 n k:=by
  have hproj:∀j,((actualSiteLift432
      (toNativeSite (actualPhysicalMeshSite432 (n:=n) x)) j:ℤ):ZMod n)=
      (x j:ZMod n):=by
    intro j
    have hh:=congrFun (actualSiteLiftProjection432 (toNativeSite (actualPhysicalMeshSite432 (n:=n) x))) j
    change ((actualSiteLift432 (toNativeSite (actualPhysicalMeshSite432 (n:=n) x)) j:ℤ):ZMod n)=toNativeSite (actualPhysicalMeshSite432 (n:=n) x) j at hh
    rw [actualPhysicalMeshSiteNative432] at hh
    simpa only [actualPhysicalMeshSiteNative432,nativeDisplacement] using hh
  choose k hk using fun j=>(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hproj j)
  refine ⟨-k,?_⟩
  funext j
  change _=x j+(n:ℤ)*(-k j)
  linarith [hk j]

theorem actualPhysicalMeshContains432 {H:ℕ}(P:PeriodicRect432 n H)
    (x:Index)(hx:integralContains432 (standardRectLift432 P) x):
    periodicRectContains432 P (actualPhysicalVertexPoint432
      (actualPhysicalMeshSite432 (n:=n) x)):=by
  obtain ⟨k,hk⟩:=actualPhysicalMeshSitePeriod432 (n:=n) x
  have hX:contains (standardRectLift432 P) (fun j=>(x j:ℚ)):=by
    intro j
    change ((standardRectLift432 P).lo j:ℚ)≤(x j:ℚ)∧(x j:ℚ)≤((standardRectLift432 P).hi j:ℚ)
    exact ⟨by exact_mod_cast (hx j).1,by exact_mod_cast (hx j).2⟩
  have hP:periodicRectContains432 P (fun j=>(x j:ℚ)):=⟨0,by simpa [shiftRect432,periodShiftVector432] using hX⟩
  have hh:=periodicContainsShift432 P (fun j=>(x j:ℚ)) k hP
  unfold actualPhysicalVertexPoint432
  rw [hk]
  have he:(fun j=>((x+periodShiftVector432 n k) j:ℚ))=
      periodicPointShift432 n (fun j=>(x j:ℚ)) k:=by
    funext j
    simp [periodicPointShift432,Pi.add_apply,Int.cast_add]
  rwa [he]

theorem actualIntegralInteriorOrBoundary432(P:Rect)(x:Index)
    (hx:integralContains432 P x):
    relInterior P (fun j=>(x j:ℚ))∨actualBoundaryVertex432 P x:=by
  classical
  by_cases h:relInterior P (fun j=>(x j:ℚ))
  · exact Or.inl h
  · right
    unfold relInterior at h
    push_neg at h
    obtain ⟨j,hj⟩:=h
    have hne:P.lo j≠P.hi j:=by
      intro he
      have hh:=hx j
      have hv:x j=P.lo j:=by omega
      simp [he,hv] at hj
    have hActive:j∈active P:=by
      have ho:=P.ordered j
      simp [active];omega
    rw [if_neg hne] at hj
    have hh:=hx j
    by_cases hl:x j=P.lo j
    · exact ⟨j,false,hActive,hx,by simpa using hl⟩
    · have hR:x j=P.hi j:=by
        by_contra hr
        have h1:P.lo j<x j:=by omega
        have h2:x j<P.hi j:=by omega
        exact hj ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
      exact ⟨j,true,hActive,hx,by simpa using hR⟩

/-- A true unit edge midpoint in the rectangle but not relative
interior lies on an active boundary facet OTHER than its own direction.
Both endpoints are on that SAME actual facet, not merely in boundary.
This is the exact hypothesis of MeshPath. -/
theorem actualLiftedBoundaryEdgeSameFace432(P:Rect)(x:Index)(i:Fin 4)
    (h:contains P (actualLiftedLinkMid432 x i))
    (hn:¬relInterior P (actualLiftedLinkMid432 x i)):
    ∃j b,j≠i∧actualBoundaryFaceVertex432 P j b x∧
      actualBoundaryFaceVertex432 P j b (x+actualAxisUnit432 i):=by
  classical
  obtain ⟨hx,hy⟩:=actualLiftedLinkWhole432 P x i h
  have hx':integralContains432 P x:=by
    intro j
    have hh:=hx j
    change (P.lo j:ℚ)≤(x j:ℚ)∧(x j:ℚ)≤(P.hi j:ℚ) at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  have hy':integralContains432 P (x+actualAxisUnit432 i):=by
    intro j
    have hh:=hy j
    change (P.lo j:ℚ)≤((x+actualAxisUnit432 i) j:ℤ)∧(((x+actualAxisUnit432 i) j:ℤ):ℚ)≤(P.hi j:ℚ) at hh
    exact ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩
  unfold relInterior at hn
  push_neg at hn
  obtain ⟨j,hj⟩:=hn
  have hne:P.lo j≠P.hi j:=by
    intro he
    have hJ:=h j
    have hJ2:actualLiftedLinkMid432 x i j≤(P.lo j:ℚ):=by simpa [←he] using hJ.2
    have hh:actualLiftedLinkMid432 x i j=(P.lo j:ℚ):=le_antisymm hJ2 hJ.1
    simp [he,hh] at hj
  have hActive:j∈active P:=by
    have ho:=P.ordered j
    simp [active];omega
  rw [if_neg hne] at hj
  have hJ:=h j
  have hb:actualLiftedLinkMid432 x i j=(P.lo j:ℚ)∨
      actualLiftedLinkMid432 x i j=(P.hi j:ℚ):=by
    rcases lt_or_eq_of_le hJ.1 with hl|hl
    · exact Or.inr (le_antisymm hJ.2 (le_of_not_gt (fun hu=>hj ⟨hl,hu⟩)))
    · exact Or.inl hl.symm
  have hji:j≠i:=by
    intro he
    subst j
    simp [actualLiftedLinkMid432,actualAxisUnit432] at hb
    rcases hb with hB|hB
    · have hh:(2:ℚ)*(x i:ℚ)+1=2*(P.lo i:ℚ):=by linarith
      have hz:(2:ℤ)*x i+1=2*P.lo i:=by exact_mod_cast hh
      omega
    · have hh:(2:ℚ)*(x i:ℚ)+1=2*(P.hi i:ℚ):=by linarith
      have hz:(2:ℤ)*x i+1=2*P.hi i:=by exact_mod_cast hh
      omega
  rcases hb with hb|hb
  · have hEq:x j=P.lo j:=by
      simp [actualLiftedLinkMid432,actualAxisUnit432,hji] at hb
      exact_mod_cast hb
    exact ⟨j,false,hji,⟨hActive,hx',by simpa using hEq⟩,
      ⟨hActive,hy',by simpa [actualAxisUnit432,hji,Pi.add_apply] using hEq⟩⟩
  · have hEq:x j=P.hi j:=by
      simp [actualLiftedLinkMid432,actualAxisUnit432,hji] at hb
      exact_mod_cast hb
    exact ⟨j,true,hji,⟨hActive,hx',by simpa using hEq⟩,
      ⟨hActive,hy',by simpa [actualAxisUnit432,hji,Pi.add_apply] using hEq⟩⟩


/-- Actual physical tuple advance commutes with the true lifted
integer elementary successor, including wrap. -/
theorem actualPhysicalMeshAdvance432(x:Index)(i:Fin 4):
    actualPhysicalMeshSite432 (n:=n) (x+actualAxisUnit432 i)=
      ActualFiniteSU2OverlapU01.advance (actualPhysicalMeshSite432 (n:=n) x) i:=by
  have h:toNativeSite (actualPhysicalMeshSite432 (n:=n) (x+actualAxisUnit432 i))=
      toNativeSite (ActualFiniteSU2OverlapU01.advance (actualPhysicalMeshSite432 (n:=n) x) i):=by
    funext j
    rw [actualPhysicalMeshSiteNative432]
    have hX:=congrFun (actualPhysicalMeshSiteNative432 (n:=n) x) j
    change ((x+actualAxisUnit432 i) j:ZMod n)=
      toNativeSite (ActualFiniteSU2OverlapU01.advance (actualPhysicalMeshSite432 (n:=n) x) i) j
    simp only [toNativeSite] at hX ⊢
    rw [coordAdvance]
    by_cases he:j=i
    · subst j
      simp [actualAxisUnit432,Pi.add_apply,Int.cast_add,Fin.val_add,
        ZMod.natCast_mod,Nat.cast_add,hX,nativeDisplacement]
    · simp [actualAxisUnit432,Pi.add_apply,he,Ne.symm he,hX,nativeDisplacement]
  apply siteCoordInjective
  intro j
  exact congrFun h j

/-- The actual canonical physical midpoint is the true lifted
midpoint plus precisely one integer period vector. -/
theorem actualPhysicalMeshMidShift432(x:Index)(i:Fin 4):
    ∃k:Index,actualStoredLinkMid432 (actualPhysicalMeshSite432 (n:=n) x,i)=
      periodicPointShift432 n (actualLiftedLinkMid432 x i) k:=by
  obtain ⟨k,hk⟩:=actualPhysicalMeshSitePeriod432 (n:=n) x
  refine ⟨k,?_⟩
  rw [actualStoredMidLift432,hk]
  funext j
  simp [actualLiftedLinkMid432,periodicPointShift432,Pi.add_apply,Int.cast_add]
  ring

theorem actualStandardRectInteriorIff432 {H:ℕ}(P:PeriodicRect432 n H)
    (hlarge:8*H<n)(x:QPoint432)(hx:contains (standardRectLift432 P) x):
    periodicRectInterior432 P x↔relInterior (standardRectLift432 P) x:=by
  constructor
  · intro h
    obtain ⟨k,hk⟩:=h
    have hMeet:meets (standardRectLift432 P)
        (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)):=
      commonPoint_meets hx (relInterior_contains _ _ hk)
    have hMeet0:meets (standardRectLift432 P)
        (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n 0)):=by
      simpa [shiftRect432,periodShiftVector432,meets] using (standardRectLift432 P).ordered
    have hk0:=actualMeetingLiftUnique432 hlarge P P k 0 hMeet hMeet0
    subst k
    simpa [shiftRect432,periodShiftVector432,relInterior] using hk
  · intro h
    exact ⟨0,by simpa [shiftRect432,periodShiftVector432,relInterior] using h⟩


theorem actualUnitL1Orientation432(x y:Index)
    (h:actualIntegerL1Nat432 x y=1):
    ∃i:Fin 4,y=x+actualAxisUnit432 i∨x=y+actualAxisUnit432 i:=by
  classical
  have hi:∃i:Fin 4,0<(x i-y i).natAbs:=by
    by_contra! hn
    have h0:actualIntegerL1Nat432 x y=0:=by
      unfold actualIntegerL1Nat432
      exact Finset.sum_eq_zero (fun j _=>Nat.eq_zero_of_le_zero (hn j))
    omega
  obtain ⟨i,hi⟩:=hi
  have hEq:=h
  unfold actualIntegerL1Nat432 at hEq
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hEq
  have hI:(x i-y i).natAbs=1:=by omega
  have hRest:∑j∈Finset.univ.erase i,(x j-y j).natAbs=0:=by omega
  have hOther:∀j:Fin 4,j≠i → x j=y j:=by
    intro j hj
    have hh:(x j-y j).natAbs≤∑k∈Finset.univ.erase i,(x k-y k).natAbs:=
      Finset.single_le_sum (f:=fun k=>(x k-y k).natAbs) (fun k _=>Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    rw [hRest] at hh
    omega
  have hor:y i=x i+1∨x i=y i+1:=by omega
  refine ⟨i,?_⟩
  rcases hor with hp|hm
  · left;funext j
    by_cases he:j=i
    · subst j;simpa [actualAxisUnit432,Pi.add_apply] using hp
    · simpa [actualAxisUnit432,Pi.add_apply,he] using (hOther j he).symm
  · right;funext j
    by_cases he:j=i
    · subst j;simpa [actualAxisUnit432,Pi.add_apply] using hm
    · simpa [actualAxisUnit432,Pi.add_apply,he] using hOther j he

theorem actualUnitL1Length432(x:Index)(i:Fin 4):
    actualBoundaryL1432 x (x+actualAxisUnit432 i)=1:=by
  unfold actualBoundaryL1432
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hh:∑j∈Finset.univ.erase i,|((x j-(x+actualAxisUnit432 i) j:ℤ):ℝ)|=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    have he:j≠i:=(Finset.mem_erase.mp hj).1
    simp [actualAxisUnit432,Pi.add_apply,he]
  rw [hh,zero_add]
  simp [actualAxisUnit432,Pi.add_apply]


variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "Cell" => ActualPeriodicCell432 r a originalCubes

/-- Actual positive unit edge with both endpoints on the same
geometric facet is a physical boundary edge of its original cell,
with the strict true midpoint owner. -/
theorem actualPhysicalSameFacetBoundaryEdge432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:8*H<n)(c:Cell)(x:Index)(i j:Fin 4)(b:Bool)
    (hx:actualBoundaryFaceVertex432 (standardRectLift432 c.val) j b x)
    (hy:actualBoundaryFaceVertex432 (standardRectLift432 c.val) j b (x+actualAxisUnit432 i)):
    let C:=actualPeriodicCellComplex432 r a originalCubes G
    let e:ActualFiniteSU2OverlapU01.Link n:=(actualPhysicalMeshSite432 (n:=n) x,i)
    e∈C.closure c ∧ C.owns e≠c:=by
  classical
  dsimp
  let P:=standardRectLift432 c.val
  let m:=actualLiftedLinkMid432 x i
  have hij:i≠j:=by
    intro he;subst i
    have hh:x j=(if b then P.hi j else P.lo j):=hx.2.2
    have hy':(x+actualAxisUnit432 j) j=(if b then P.hi j else P.lo j):=hy.2.2
    simp [actualAxisUnit432,Pi.add_apply] at hy'
    omega
  have hm:contains P m:=by
    intro k
    have hu:=hx.2.1 k
    have hv:=hy.2.1 k
    dsimp [m,actualLiftedLinkMid432]
    by_cases he:k=i
    · subst k
      simp [actualAxisUnit432,Pi.add_apply] at hv ⊢
      have hL:(P.lo i:ℚ)≤x i:=by exact_mod_cast hu.1
      have hU:(x i:ℚ)+1≤P.hi i:=by exact_mod_cast hv.2
      constructor <;> linarith
    · simpa [actualAxisUnit432,he] using
      (show (P.lo k:ℚ)≤x k∧(x k:ℚ)≤P.hi k from
        ⟨by exact_mod_cast hu.1,by exact_mod_cast hu.2⟩)
  have hn:¬relInterior P m:=by
    intro h
    have hA:=hx.1
    have hne:P.lo j≠P.hi j:=by
      have hLt:(standardRectLift432 c.val).lo j<(standardRectLift432 c.val).hi j:=by simpa [active] using hA
      exact ne_of_lt hLt
    have hh:=h j
    rw [if_neg hne] at hh
    have hEq:m j=(if b then (P.hi j:ℚ) else (P.lo j:ℚ)):=by
      cases b <;> simp [m,actualLiftedLinkMid432,actualAxisUnit432,Ne.symm hij] <;>
        exact_mod_cast hx.2.2
    cases b <;> simp at hEq <;> linarith
  obtain ⟨k,hk⟩:=actualPhysicalMeshMidShift432 (n:=n) x i
  have hPer:periodicRectContains432 c.val m:=
    ⟨0,by simpa [shiftRect432,periodShiftVector432] using hm⟩
  have hPhys:periodicRectContains432 c.val (actualStoredLinkMid432 (actualPhysicalMeshSite432 (n:=n) x,i)):=by
    rw [hk];exact periodicContainsShift432 c.val m k hPer
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hPhys⟩,?_⟩
  intro hOwn
  have hi:=actualCellOfPointInterior432 r a originalCubes G
    (actualStoredLinkMid432 (actualPhysicalMeshSite432 (n:=n) x,i))
  change actualCellOfPoint432 r a originalCubes G
    (actualStoredLinkMid432 (actualPhysicalMeshSite432 (n:=n) x,i))=c at hOwn
  rw [hOwn,hk] at hi
  have hmI:periodicRectInterior432 c.val m:=(periodicInteriorShiftIff432 c.val m k).mp hi
  exact hn ((actualStandardRectInteriorIff432 c.val hlarge m hm).mp hmI)


#print axioms actualRectBoundaryMeshMem432
#print axioms actualPhysicalMeshSiteInjective432
#print axioms actualPhysicalMeshContains432
#print axioms actualPhysicalMeshSitePeriod432
#print axioms actualLiftedBoundaryEdgeSameFace432
#print axioms actualPhysicalMeshAdvance432
#print axioms actualStandardRectInteriorIff432
#print axioms actualUnitL1Orientation432
#print axioms actualUnitL1Length432
#print axioms actualPhysicalSameFacetBoundaryEdge432
end
end XuGap.ActualRepairRectCuts432
