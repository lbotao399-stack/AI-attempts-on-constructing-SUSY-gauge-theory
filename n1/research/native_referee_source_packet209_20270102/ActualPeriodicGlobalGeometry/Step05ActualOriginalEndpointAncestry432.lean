import Step05ActualOriginalPeriodicPatchDescent432
import Step05ActualOriginalCubes432

/-! Exact coordinate endpoint ancestry through original cuts/facets.
The B40H local original-cube patch supplies ALL endpoint ancestors,
so no separate descendant-chain distance estimate is needed.
Native replay pending. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

def actualAllParentEndpoints432(A:Finset Rect)(j:Fin 4):Finset ℤ:=
  A.biUnion (fun P=>({P.lo j,P.hi j}:Finset ℤ))

theorem actualCutEndpointAncestry432(A:Finset Rect)(P R:Rect)(hP:P∈A)
    (hR:R∈cutPieces A P)(j:Fin 4):
    R.lo j∈actualAllParentEndpoints432 A j∧R.hi j∈actualAllParentEndpoints432 A j:=by
  classical
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hR
  have hu:(q.val.1 j).val∈cutEndpoints A P j:=(q.val.1 j).property
  have hv:(q.val.2 j).val∈cutEndpoints A P j:=(q.val.2 j).property
  have hIn:∀z,z∈cutEndpoints A P j → z∈actualAllParentEndpoints432 A j:=by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact Finset.mem_biUnion.mpr ⟨P,hP,h⟩
    · obtain ⟨Q,hQ,hzQ⟩:=Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨Q,(Finset.mem_filter.mp hQ).1,(Finset.mem_filter.mp hzQ).1⟩
  exact ⟨hIn _ hu,hIn _ hv⟩

theorem actualRetainedEndpointAncestry432(A:Finset Rect)(rank:Rect → ℕ)(j:Fin 4):
    actualAllParentEndpoints432 (actualLiftRetainAll432 A rank) j⊆
      actualAllParentEndpoints432 A j:=by
  classical
  intro z hz
  obtain ⟨R,hR,hzR⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp hR
  obtain ⟨hl,hh⟩:=actualCutEndpointAncestry432 A P R hP (Finset.mem_filter.mp hRP).1 j
  have he:z=R.lo j∨z=R.hi j:=by simpa using hzR
  rcases he with rfl|rfl
  · exact hl
  · exact hh

/-- Freezing an actual facet to a parent endpoint introduces no new
coordinate endpoint in any axis. -/
theorem actualFacetEndpointAncestry432(A:Finset Rect)(j:Fin 4):
    actualAllParentEndpoints432 (A.biUnion actualFacets432) j⊆
      actualAllParentEndpoints432 A j:=by
  classical
  intro z hz
  obtain ⟨R,hR,hzR⟩:=Finset.mem_biUnion.mp hz
  obtain ⟨P,hP,hRP⟩:=Finset.mem_biUnion.mp hR
  obtain ⟨⟨i,b⟩,_,rfl⟩:=Finset.mem_image.mp hRP
  apply Finset.mem_biUnion.mpr
  refine ⟨P,hP,?_⟩
  by_cases h:j=i
  · subst j
    cases b
    · have hh:z=P.lo i:=by simpa [freezeFacet432] using hzR
      simp [hh]
    · have hh:z=P.hi i:=by simpa [freezeFacet432] using hzR
      simp [hh]
  · simpa [freezeFacet432,h] using hzR

theorem actualDescendantEndpointAncestry432(rank:Rect → ℕ):
    ∀k (A:Finset Rect)(j:Fin 4),
      actualAllParentEndpoints432 (actualLiftDescend432 rank k A) j⊆
        actualAllParentEndpoints432 A j:=by
  classical
  intro k
  induction k with
  | zero =>simp [actualLiftDescend432,actualAllParentEndpoints432]
  | succ k ih =>
    intro A j z hz
    simp only [actualLiftDescend432,actualAllParentEndpoints432,Finset.union_biUnion] at hz
    rcases Finset.mem_union.mp hz with h|h
    · exact actualRetainedEndpointAncestry432 A rank j h
    · exact actualRetainedEndpointAncestry432 A rank j
        (actualFacetEndpointAncestry432 (actualLiftRetainAll432 A rank) j
          (ih _ j h))

theorem actualDescendantPositiveWidth432(rank:Rect → ℕ)(A:Finset Rect)(k C0:ℕ)
    (hSep:∀j,∀u∈actualAllParentEndpoints432 A j,
      ∀v∈actualAllParentEndpoints432 A j,u≠v → (C0:ℤ)≤|u-v|)
    (R:Rect)(hR:R∈actualLiftDescend432 rank k A)(j:Fin 4)(hj:j∈active R):
    (C0:ℤ)≤R.hi j-R.lo j:=by
  have h1:R.lo j∈actualAllParentEndpoints432 A j:=
    actualDescendantEndpointAncestry432 rank k A j (Finset.mem_biUnion.mpr ⟨R,hR,by simp⟩)
  have h2:R.hi j∈actualAllParentEndpoints432 A j:=
    actualDescendantEndpointAncestry432 rank k A j (Finset.mem_biUnion.mpr ⟨R,hR,by simp⟩)
  have ht:R.lo j<R.hi j:=by simpa [active] using hj
  simpa [abs_of_nonneg (sub_nonneg.mpr ht.le)] using hSep j _ h2 _ h1 (ne_of_gt ht)

/-- Actual periodic width registration from complete original local
endpoint roster in B40H; original radius endpoint separation must be
supplied on that literal roster, NOT arbitrary geometry. -/
theorem actualPeriodicPositiveWidthFromLocalEndpoints432 {H:ℕ}
    (r:ℕ)(a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (original:Finset (PeriodicRect432 n H))(hlarge:44*H<n)(C0:ℕ)
    (hSep:∀x:Site n,∀j,
      ∀u∈actualAllParentEndpoints432 (periodicWindowParents432 original x (40*H)) j,
      ∀v∈actualAllParentEndpoints432 (periodicWindowParents432 original x (40*H)) j,
      u≠v → (C0:ℤ)≤|u-v|)
    (Q:PeriodicRect432 n H)(hQ:Q∈actualDescendingCells432 r a 5 original)
    (j:Fin 4)(hj:j∈active (standardRectLift432 Q)):
    (C0:ℤ)≤(standardRectLift432 Q).hi j-(standardRectLift432 Q).lo j:=by
  classical
  let x:=Q.1
  let A:=periodicWindowParents432 original x (40*H)
  let R:=standardRectLift432 Q
  have hWin:meets (queryWindowRect432 x (20*H)) R:=by
    intro i
    change actualSiteLift432 x i-(20*H:ℤ)≤R.hi i∧R.lo i≤actualSiteLift432 x i+(20*H:ℤ)
    have hLo:R.lo i=actualSiteLift432 x i:=rfl
    have hOrd:=R.ordered i
    have hPos:(0:ℤ)≤20*H:=by positivity
    omega
  have hRwin:R∈periodicWindowParents432 (actualDescendingCells432 r a 5 original) x (20*H):=
    Finset.mem_biUnion.mpr ⟨Q,hQ,by
      have h:=periodicWindowLiftComplete432 x (20*H) (by omega) Q 0
      simpa [shiftRect432,periodShiftVector432] using h (by simpa [shiftRect432,periodShiftVector432] using hWin)⟩
  have hEq:=actualPeriodicPatchAllDescents432 r a 5 original A x (20*H) (40*H)
    (by omega) (by omega) (by omega)
    (actualPeriodicWindowRestrict432 original x (40*H) (40*H) le_rfl (by omega))
    (periodicWindowWidth432 original x (40*H))
  rw [←hEq] at hRwin
  exact actualDescendantPositiveWidth432 (rectOriginalRank432 r a) A 5 C0
    (hSep x) R (Finset.mem_filter.mp hRwin).1 j hj

theorem actualCenteredCubeShift432(X T:Index)(R:ℕ):
    shiftRect432 (actualCenteredCubeLift432 X R) T=
      actualCenteredCubeLift432 (X+T) R:=by
  apply subrect_antisymm
  all_goals intro j
  all_goals simp [shiftRect432,actualCenteredCubeLift432,Pi.add_apply] <;> constructor <;> omega

/-- Every actual lifted original cube in the B40H query derives
from its literal selected center/radius, with actual center lift
within 42H of anchor. No extra arbitrary box source. -/
theorem actualOriginalWindowCubeUnpack432(H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(anchor:Site n)(P:Rect)
    (hP:P∈periodicWindowParents432 (actualOriginalCubes432 H C0 hH hC hRoom a ha) anchor (40*H)):
    ∃x∈actualOriginalCenters432 (1000*H) H a,∃X:Index,
      nativeDisplacement (n:=n) X=x∧
      P=actualCenteredCubeLift432 X (actualOriginalRadius432 H C0 a x)∧
      ∀j,|X j-actualSiteLift432 anchor j|≤(42*H:ℤ):=by
  classical
  obtain ⟨Q,hQ,hL⟩:=Finset.mem_biUnion.mp hP
  obtain ⟨k,hPk,hWin⟩:=periodicWindowLiftUnpack432 anchor (40*H) Q P hL
  unfold actualOriginalCubes432 at hQ
  obtain ⟨x,_,hQx⟩:=Finset.mem_image.mp hQ
  let raw:=actualCenteredCubeLift432 (actualSiteLift432 x.val)
    (actualOriginalRadius432 H C0 a x.val)
  have hRaw:∀j,raw.hi j-raw.lo j≤(4*H:ℤ):=by
    intro j
    have hh:(actualOriginalRadius432 H C0 a x.val:ℤ)≤(2*H:ℤ):=
      by exact_mod_cast (actualOriginalRadiusValid432 H C0 hH hC hRoom a ha x.val x.property).2
    dsimp [raw,actualCenteredCubeLift432];omega
  have hQn:normalizeRect432 (n:=n) H raw hRaw=Q:=hQx
  obtain ⟨s,hs⟩:=actualNormalizeRectLift432 (n:=n) H raw hRaw
  rw [hQn] at hs
  let X:=actualSiteLift432 x.val+periodShiftVector432 n (k-s)
  have hP':P=actualCenteredCubeLift432 X (actualOriginalRadius432 H C0 a x.val):=by
    rw [hPk,←show shiftRect432 raw (periodShiftVector432 n (k-s))=
      shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n k) from by
        rw [←hs,shiftRectAdd432,←periodShiftAdd432]
        congr 1
        abel]
    exact actualCenteredCubeShift432 _ _ _
  have hX:nativeDisplacement (n:=n) X=x.val:=by
    funext j
    have h0:=congrFun (actualSiteLiftProjection432 x.val) j
    simpa [X,nativeDisplacement,periodShiftVector432,Pi.add_apply,Int.cast_add,Int.cast_mul] using h0
  refine ⟨x.val,x.property,X,hX,hP',?_⟩
  intro j
  have hh:=hWin j
  rw [hP'] at hh
  have hR:(actualOriginalRadius432 H C0 a x.val:ℤ)≤(2*H:ℤ):=
    by exact_mod_cast (actualOriginalRadiusValid432 H C0 hH hC hRoom a ha x.val x.property).2
  change actualSiteLift432 anchor j-(40*H:ℤ)≤X j+
      (actualOriginalRadius432 H C0 a x.val:ℤ)∧
      X j-(actualOriginalRadius432 H C0 a x.val:ℤ)≤actualSiteLift432 anchor j+(40*H:ℤ) at hh
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- True physical selected center displacement equals the lifted
coordinate difference inside the actual B40H patch. The unique
near-offset uses original period≫1000H. -/
theorem actualOriginalWindowCentersOffset432(H:ℕ)(hlarge:2000*H<n)
    (anchor x y:Site n)(X Y:Index)
    (hX:nativeDisplacement (n:=n) X=x)(hY:nativeDisplacement (n:=n) Y=y)
    (hx:∀j,|X j-actualSiteLift432 anchor j|≤(42*H:ℤ))
    (hy:∀j,|Y j-actualSiteLift432 anchor j|≤(42*H:ℤ)):
    nativeSupDist x y≤84*H∧actualNearOffset432 x y=Y-X:=by
  classical
  have hGap:∀j,|Y j-X j|≤(84*H:ℤ):=by
    intro j
    have h1:=abs_le.mp (hx j)
    have h2:=abs_le.mp (hy j)
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hShift:torusShift x (Y-X)=y:=by
    funext j
    have h1:=congrFun hX j
    have h2:=congrFun hY j
    change (X j:ZMod n)=x j at h1
    change (Y j:ZMod n)=y j at h2
    simp [torusShift,Pi.sub_apply,Int.cast_sub,←h1,←h2]
  have hD:nativeSupDist x y≤84*H:=by
    apply Nat.find_min' (existsRadius x y)
    exact ⟨Y-X,hShift,fun j=>by simpa [Pi.sub_apply] using hGap j⟩
  refine ⟨hD,?_⟩
  funext j
  have hNear:=actualNearOffsetSpec432 x y
  have hNearB:|actualNearOffset432 x y j|≤(84*H:ℤ):=
    (hNear.2 j).trans (by exact_mod_cast hD)
  have hMod:(actualNearOffset432 x y j:ZMod n)=((Y-X) j:ZMod n):=by
    have h1:=congrFun hNear.1 j
    have h2:=congrFun hShift j
    change x j+(actualNearOffset432 x y j:ZMod n)=y j at h1
    change x j+((Y-X) j:ZMod n)=y j at h2
    exact add_left_cancel (h1.trans h2.symm)
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hMod
  have hP:(0:ℤ)<n:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hN:(168*H:ℤ)<n:=by exact_mod_cast (show 168*H<n by omega)
  have hb:=abs_le.mp hNearB
  have hc:=abs_le.mp (hGap j)
  by_contra he
  have hk0:k≠0:=by intro h;rw [h,mul_zero] at hk;exact he (by omega)
  by_cases hp:0<k
  · have hh:(n:ℤ)≤(n:ℤ)*k:=by
      simpa using mul_le_mul_of_nonneg_left (show 1≤k by omega) hP.le
    simp [Pi.sub_apply] at hk he ⊢
    linarith
  · have hh:(n:ℤ)*k≤-(n:ℤ):=by
      simpa using mul_le_mul_of_nonneg_left (show k≤ -1 by omega) hP.le
    simp [Pi.sub_apply] at hk he ⊢
    linarith

/-- Actual original B40H endpoint values are separated by C0
when distinct. Same selected center may reuse the same endpoint;
different endpoints of that center are 2R apart. Different
selected centers have proper-color order and original first-radius
endpoint tests, because all pair distances≤84H<1000H. -/
theorem actualOriginalWindowEndpointSeparation432(H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hlarge:2000*H<n)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(anchor:Site n)(j:Fin 4)
    (u v:ℤ)
    (hu:u∈actualAllParentEndpoints432 (periodicWindowParents432
      (actualOriginalCubes432 H C0 hH hC hRoom a ha) anchor (40*H)) j)
    (hv:v∈actualAllParentEndpoints432 (periodicWindowParents432
      (actualOriginalCubes432 H C0 hH hC hRoom a ha) anchor (40*H)) j)
    (hne:u≠v):(C0:ℤ)≤|u-v|:=by
  classical
  obtain ⟨P,hP,huP⟩:=Finset.mem_biUnion.mp hu
  obtain ⟨Q,hQ,hvQ⟩:=Finset.mem_biUnion.mp hv
  obtain ⟨x,hx,X,hX,hPX,hAnchorX⟩:=actualOriginalWindowCubeUnpack432 H C0 hH hC hRoom a ha anchor P hP
  obtain ⟨y,hy,Y,hY,hQY,hAnchorY⟩:=actualOriginalWindowCubeUnpack432 H C0 hH hC hRoom a ha anchor Q hQ
  obtain ⟨hD,hOffset⟩:=actualOriginalWindowCentersOffset432 H hlarge anchor x y X Y hX hY hAnchorX hAnchorY
  have huS:∃b:Bool,u=X j+actualEndpointSign432 b*(actualOriginalRadius432 H C0 a x:ℤ):=by
    rw [hPX] at huP
    have hh:u=X j-(actualOriginalRadius432 H C0 a x:ℤ)∨
      u=X j+(actualOriginalRadius432 H C0 a x:ℤ):=by simpa [actualCenteredCubeLift432] using huP
    rcases hh with h|h
    · exact ⟨false,by simpa [actualEndpointSign432,sub_eq_add_neg] using h⟩
    · exact ⟨true,by simpa [actualEndpointSign432,sub_eq_add_neg] using h⟩
  have hvS:∃b:Bool,v=Y j+actualEndpointSign432 b*(actualOriginalRadius432 H C0 a y:ℤ):=by
    rw [hQY] at hvQ
    have hh:v=Y j-(actualOriginalRadius432 H C0 a y:ℤ)∨
      v=Y j+(actualOriginalRadius432 H C0 a y:ℤ):=by simpa [actualCenteredCubeLift432] using hvQ
    rcases hh with h|h
    · exact ⟨false,by simpa [actualEndpointSign432,sub_eq_add_neg] using h⟩
    · exact ⟨true,by simpa [actualEndpointSign432,sub_eq_add_neg] using h⟩
  obtain ⟨b,huS⟩:=huS
  obtain ⟨b',hvS⟩:=hvS
  by_cases he:x=y
  · cases he
    have hXY:X=Y:=by
      have hd:nativeSupDist x x=0:=by
        apply Nat.eq_zero_of_le_zero
        apply Nat.find_min' (existsRadius x x)
        exact ⟨(0:Index),by funext i; simp [torusShift],by intro i; simp⟩
      have hh:∀i,actualNearOffset432 x x i=0:=by
        intro i
        have h:=(actualNearOffsetSpec432 x x).2 i
        rw [hd] at h
        have hh:=abs_le.mp h
        omega
      funext i
      have ho:=congrFun hOffset i
      rw [hh] at ho
      change 0=Y i-X i at ho
      omega
    have hR:(H:ℤ)+1≤(actualOriginalRadius432 H C0 a x:ℤ):=
      by exact_mod_cast (actualOriginalRadiusValid432 H C0 hH hC hRoom a ha x hx).1
    have hRoom':(C0:ℤ)≤H:=by exact_mod_cast (show C0≤H by omega)
    rw [←hXY] at hvS
    cases b <;> cases b' <;> simp [actualEndpointSign432] at huS hvS
    all_goals first
      | exact False.elim (hne (huS.trans hvS.symm))
      | (rw [huS,hvS]; rw [abs_of_nonpos (by linarith)]; linarith; done)
      | (rw [huS,hvS]; rw [abs_of_nonneg (by linarith)]; linarith; done)
  · have hNear:nativeSupDist x y≤1000*H:=by omega
    have hColor:actualOriginalTorusColor432 (1000*H) a x≠
        actualOriginalTorusColor432 (1000*H) a y:=
      actualOriginalTorusProper432 (1000*H) a ha x y hNear he
    rcases lt_or_gt_of_ne hColor with hc|hc
    · obtain ⟨_,hOffset'⟩:=actualOriginalWindowCentersOffset432 H hlarge anchor y x Y X hY hX hAnchorY hAnchorX
      have hNear':nativeSupDist y x≤1000*H:=by
        exact ((actualOriginalWindowCentersOffset432 H hlarge anchor y x Y X hY hX hAnchorY hAnchorX).1).trans (by omega)
      have hh:=actualOriginalRadiusEndpointSeparation432 H C0 hH hC a ha y x hy hx hc hNear' j b' b
      rw [hOffset'] at hh
      rw [huS,hvS,abs_sub_comm]
      convert hh using 1 <;> congr 1 <;> simp [Pi.sub_apply] <;> ring
    · have hh:=actualOriginalRadiusEndpointSeparation432 H C0 hH hC a ha x y hx hy hc hNear j b b'
      rw [hOffset] at hh
      rw [huS,hvS]
      convert hh using 1 <;> congr 1 <;> simp [Pi.sub_apply] <;> ring

/-- Fully explicit original lower width proof, no hSep supplied.
Combine literal original selected radius history and the complete
B40H parent endpoint ancestry at all five descending passes. -/
theorem actualOriginalRetainedPositiveWidth432(H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hlarge:2000*H<n)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a)(Q:PeriodicRect432 n H)
    (hQ:Q∈actualDescendingCells432 (1000*H) a 5
      (actualOriginalCubes432 H C0 hH hC hRoom a ha))
    (j:Fin 4)(hj:j∈active (standardRectLift432 Q)):
    (C0:ℤ)≤(standardRectLift432 Q).hi j-(standardRectLift432 Q).lo j:=by
  exact actualPeriodicPositiveWidthFromLocalEndpoints432 (1000*H) a
    (actualOriginalCubes432 H C0 hH hC hRoom a ha) (by omega) C0
    (fun x j u hu v hv hne=>
      actualOriginalWindowEndpointSeparation432 H C0 hH hC hRoom hlarge a ha x j u v hu hv hne)
    Q hQ j hj


#print axioms actualPeriodicPositiveWidthFromLocalEndpoints432
#print axioms actualOriginalRetainedPositiveWidth432
end
end XuGap.ActualRepairRectCuts432
