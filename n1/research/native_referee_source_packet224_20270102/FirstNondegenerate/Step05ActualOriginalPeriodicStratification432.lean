import Step05ActualOriginalPeriodicPatchDescent432
import Step05ActualOriginalCubes432
import Mathlib.Algebra.Order.Floor.Ring

/-! Actual periodic original ξ stratification receipt from exact
five-pass common lifted patch matching, no abstract cell axioms.
Native replay pending. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem periodicInteriorShift432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432)(t:Index)
    (h:periodicRectInterior432 P x):
    periodicRectInterior432 P (periodicPointShift432 n x t):=by
  obtain ⟨k,hk⟩:=h
  refine ⟨k+t,?_⟩
  change relInterior (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n (k+t)))
    (shiftPoint432 x (periodShiftVector432 n t))
  rw [periodShiftAdd432,←shiftRectAdd432,shiftRectInterior432]
  exact hk

theorem periodicPointShiftInverse432 (x:QPoint432)(t:Index):
    periodicPointShift432 n (periodicPointShift432 n x t) (-t)=x:=by
  funext j
  simp [periodicPointShift432,periodShiftVector432,Pi.neg_apply,Int.cast_mul,Int.cast_neg]

theorem periodicContainsShiftIff432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432)(t:Index):
    periodicRectContains432 P (periodicPointShift432 n x t)↔periodicRectContains432 P x:=by
  constructor
  · intro h
    have hh:=periodicContainsShift432 P _ (-t) h
    rwa [periodicPointShiftInverse432] at hh
  · exact periodicContainsShift432 P x t

theorem periodicInteriorShiftIff432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432)(t:Index):
    periodicRectInterior432 P (periodicPointShift432 n x t)↔periodicRectInterior432 P x:=by
  constructor
  · intro h
    have hh:=periodicInteriorShift432 P _ (-t) h
    rwa [periodicPointShiftInverse432] at hh
  · exact periodicInteriorShift432 P x t

/-- Any rational point has a canonical unit cube lift around the
actual integer coordinate site, using exact integral floor and
actual periodic projection. -/
theorem actualPointCanonicalUnit432 (z:QPoint432):
    ∃x:Site n,∃k:Index,∀j,
      (actualSiteLift432 x j:ℚ)≤periodicPointShift432 n z k j ∧
      periodicPointShift432 n z k j≤(actualSiteLift432 x j:ℚ)+1:=by
  let Z:Index:=fun j=>⌊z j⌋
  let x:Site n:=nativeDisplacement Z
  have hdiv:∀j,(n:ℤ)∣actualSiteLift432 x j-Z j:=by
    intro j
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    have hh:=congrFun (actualSiteLiftProjection432 x) j
    exact hh.symm
  choose k hk using hdiv
  refine ⟨x,k,?_⟩
  intro j
  have hq:((actualSiteLift432 x j:ℤ):ℚ)-(Z j:ℚ)=
      (n:ℚ)*(k j:ℚ):=by exact_mod_cast hk j
  have hL:(Z j:ℚ)≤z j:=Int.floor_le _
  have hU:z j<(Z j:ℚ)+1:=Int.lt_floor_add_one _
  simp [periodicPointShift432,periodShiftVector432,Int.cast_mul,Int.cast_natCast]
  constructor <;> linarith

theorem actualUnitQueryInside432 (H:ℕ)(hH:0<H)(x:Site n)(z:QPoint432)
    (hz:∀j,(actualSiteLift432 x j:ℚ)≤z j∧z j≤(actualSiteLift432 x j:ℚ)+1):
    contains (queryWindowRect432 x (20*H)) z:=by
  intro j
  have hh:=hz j
  have hHq:(1:ℚ)≤(20*H:ℕ):=by exact_mod_cast (show 1≤20*H by omega)
  simp only [queryWindowRect432,Int.cast_add,Int.cast_sub,Int.cast_natCast]
  simp only [actualSiteLift432,Int.cast_natCast] at hh
  constructor <;> linarith [hh.1,hh.2,hHq]

theorem actualPeriodicIdLiftInjective432 {H:ℕ}
    (P Q:PeriodicRect432 n H)(k l:Index)
    (h:shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)=
      shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n l)):P=Q:=by
  apply Prod.ext
  · funext j
    have hl:=congrFun (congrArg Rect.lo h) j
    change ((P.1 j).val:ℤ)+(n:ℤ)*k j=((Q.1 j).val:ℤ)+(n:ℤ)*l j at hl
    have hh:=congrArg (fun w:ℤ=>(w:ZMod n)) hl
    simpa [Int.cast_add,Int.cast_mul] using hh
  · funext j
    apply Fin.ext
    have hl:=congrFun (congrArg Rect.lo h) j
    have hu:=congrFun (congrArg Rect.hi h) j
    change ((P.1 j).val:ℤ)+(n:ℤ)*k j=((Q.1 j).val:ℤ)+(n:ℤ)*l j at hl
    change ((P.1 j).val:ℤ)+((P.2 j).val:ℤ)+(n:ℤ)*k j=
      ((Q.1 j).val:ℤ)+((Q.2 j).val:ℤ)+(n:ℤ)*l j at hu
    omega

theorem actualPeriodicLowerFromLift432 {H:ℕ}
    (P Q:PeriodicRect432 n H)(k l:Index)
    (h:subrect (shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n l))
      (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k))):
    ∀y,periodicRectContains432 Q y → periodicRectContains432 P y:=by
  intro y hy
  obtain ⟨t,ht⟩:=hy
  let v:=periodShiftVector432 n (t-l)
  have hQ:shiftRect432 (shiftRect432 (standardRectLift432 Q)
      (periodShiftVector432 n l)) v=
      shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n t):=by
    rw [shiftRectAdd432,←periodShiftAdd432]
    have he:l+(t-l)=t:=by abel
    rw [he]
  have hP:shiftRect432 (shiftRect432 (standardRectLift432 P)
      (periodShiftVector432 n k)) v=
      shiftRect432 (standardRectLift432 P) (periodShiftVector432 n (k+(t-l))):=by
    rw [periodShiftAdd432,←shiftRectAdd432]
  have hShift:subrect
    (shiftRect432 (shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n l)) v)
    (shiftRect432 (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)) v):=
      (shiftRectSubrect432 _ _ _).mpr h
  rw [hQ,hP] at hShift
  exact ⟨k+(t-l),contains_subrect hShift ht⟩

theorem actualLiftAllRankGoodFromProper432 (r H:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*r) a)(hH:8*H≤r):
    ∀k (parents:Finset Rect),(∀P∈parents,∀j,P.hi j-P.lo j≤(4*H:ℤ)) → 
      actualLiftAllRankGood432 (rectOriginalRank432 r a) k parents:=by
  classical
  intro k
  induction k with
  | zero =>simp [actualLiftAllRankGood432]
  | succ k ih =>
    intro parents hw
    refine ⟨?_,?_⟩
    · intro P hP Q hQ hm hr
      exact actualMeetingRankInjective432 r H a ha hH P Q (hw P hP) (hw Q hQ) hm hr
    · exact ih _ (actualLiftFacetWidth432 _ H (actualLiftRetainedWidth432 parents _ H hw))

theorem actualOriginalCubeDim432 (H C0:ℕ)(hH:0<H)(hC:0<C0)
    (hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a):
    ∀P∈actualOriginalCubes432 H C0 hH hC hRoom a ha,
      dim (standardRectLift432 P)=4:=by
  classical
  intro P hP
  obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hP
  have hR:=actualOriginalRadiusValid432 H C0 hH hC hRoom a ha x.val x.property
  let R:=actualOriginalRadius432 H C0 a x.val
  let Q:=actualCenteredCubeLift432 (actualSiteLift432 x.val) R
  have hw:∀j,Q.hi j-Q.lo j≤(4*H:ℤ):=by
    intro j
    have hR2:(R:ℤ)≤(2*H:ℤ):=by exact_mod_cast hR.2
    change actualSiteLift432 x.val j+(R:ℤ)-(actualSiteLift432 x.val j-(R:ℤ))≤(4*H:ℤ)
    omega
  let P0:PeriodicRect432 n H:=normalizeRect432 (n:=n) H Q hw
  change dim (standardRectLift432 P0)=4
  have hact:active (standardRectLift432 P0)=Finset.univ:=by
    ext j
    simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    change ((P0.1 j).val:ℤ)<((P0.1 j).val:ℤ)+((P0.2 j).val:ℤ)
    have hlen:((P0.2 j).val:ℤ)=Q.hi j-Q.lo j:=by
      change ((Q.hi j-Q.lo j).toNat:ℤ)=Q.hi j-Q.lo j
      exact Int.toNat_of_nonneg (sub_nonneg.mpr (Q.ordered j))
    rw [hlen]
    have hb:0<(R:ℤ):=by exact_mod_cast (show 0<R by omega)
    change ((P0.1 j).val:ℤ)<((P0.1 j).val:ℤ)+
      (actualSiteLift432 x.val j+(R:ℤ)-(actualSiteLift432 x.val j-(R:ℤ)))
    omega
  simp [dim,hact]

/-- Genuine global periodic source, with original cubes produced
above. Exact local patches use D=40H,d=20H and five passes. -/
theorem actualOriginalPeriodicStratification432
    (H C0:ℕ)(hH:0<H)(hC:0<C0)(hLarge:44*H<n)
    (hRoom:2*C0*(16*4001^4+1)≤H)
    (a:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0 < instructionLaw (384*(1000*H)) a):
    ActualPeriodicStratificationReceipt432 (1000*H) a
      (actualOriginalCubes432 H C0 hH hC hRoom a ha):=by
  classical
  let cubes:=actualOriginalCubes432 H C0 hH hC hRoom a ha
  let rank:=rectOriginalRank432 (1000*H) a
  let allCells:=actualDescendingCells432 (1000*H) a 5 cubes
  let Cell:=↥allCells
  have queryFacts:∀z:QPoint432,∃x:Site n,∃t:Index,
      let q:=periodicPointShift432 n z t
      let A:=periodicWindowParents432 cubes x (40*H)
      let B:=actualLiftDescend432 rank 5 A
      (∀P∈A,dim P=4) ∧
      actualLiftAllRankGood432 rank 5 A ∧
      contains (queryWindowRect432 x (20*H)) q ∧
      B.filter (meets (queryWindowRect432 x (20*H)))=
        periodicWindowParents432 allCells x (20*H) ∧
      ∃P∈A,contains P q:=by
    intro z
    obtain ⟨x,t,hq⟩:=actualPointCanonicalUnit432 (n:=n) z
    let q:=periodicPointShift432 n z t
    let A:=periodicWindowParents432 cubes x (40*H)
    have hA:∀P∈A,dim P=4:=by
      intro P hP
      obtain ⟨Q,hQ,hLift⟩:=Finset.mem_biUnion.mp hP
      obtain ⟨k,rfl,_⟩:=periodicWindowLiftUnpack432 x (40*H) Q P hLift
      simpa [dim,shiftRectActive432] using actualOriginalCubeDim432 H C0 hH hC hRoom a ha Q hQ
    have hGood:=actualLiftAllRankGoodFromProper432 (1000*H) H a ha (by omega) 5 A
      (periodicWindowWidth432 cubes x (40*H))
    have hWin:=actualUnitQueryInside432 H hH x q hq
    have hMatch:=actualPeriodicPatchAllDescents432 (1000*H) a 5 cubes A x (20*H) (40*H)
      (by omega) (by omega) (by omega)
      (actualPeriodicWindowRestrict432 cubes x (40*H) (40*H) le_rfl (by omega))
      (periodicWindowWidth432 cubes x (40*H))
    obtain ⟨P,hP,k,hQ⟩:=actualOriginalUnitCubeCovered432 H C0 hH hC hRoom a ha x q hq
    let P1:=shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)
    have hPW:meets (queryWindowRect432 x (40*H)) P1:=
      actualWindowMeetsMonotone432 x (20*H) (40*H) (by omega) P1
        (commonPoint_meets hWin hQ)
    exact ⟨x,t,hA,hGood,hWin,hMatch,P1,
      Finset.mem_biUnion.mpr ⟨P,hP,periodicWindowLiftComplete432 x (40*H) (by omega) P k hPW⟩,hQ⟩
  -- The following two fields use exactly the above common patch,
  -- actualLiftGlobalOwnerUnique and actualLiftCellClosureOwner.
  refine ⟨?_,?_⟩
  · intro z
    obtain ⟨x,t,hA,hGood,hWin,hMatch,P,hP,hQ⟩:=queryFacts z
    let q:=periodicPointShift432 n z t
    let A:=periodicWindowParents432 cubes x (40*H)
    let B:=actualLiftDescend432 rank 5 A
    obtain ⟨R,hR,hRi⟩:=actualLiftDescendingOwnerExists432 rank 4 A hA P hP q hQ
    have hRw:=commonPoint_meets hWin (relInterior_contains R q hRi)
    have hm:R∈periodicWindowParents432 allCells x (20*H):=by
      rw [←hMatch]
      exact Finset.mem_filter.mpr ⟨hR,hRw⟩
    obtain ⟨C,hC,hCR⟩:=Finset.mem_biUnion.mp hm
    obtain ⟨k,hRlift,_⟩:=periodicWindowLiftUnpack432 x (20*H) C R hCR
    let c:Cell:=⟨C,hC⟩
    have hc:periodicRectInterior432 C z:=
      (periodicInteriorShiftIff432 C z t).mp ⟨k,by rw [←hRlift];exact hRi⟩
    refine ⟨c,hc,?_⟩
    intro d hd
    obtain ⟨l,hD⟩:=
      (periodicInteriorShiftIff432 d.val z t).mpr hd
    let S:=shiftRect432 (standardRectLift432 d.val) (periodShiftVector432 n l)
    have hSw:=commonPoint_meets hWin (relInterior_contains S q hD)
    have hS:S∈B:=by
      have hh:S∈periodicWindowParents432 allCells x (20*H):=
        Finset.mem_biUnion.mpr ⟨d.val,d.property,
          periodicWindowLiftComplete432 x (20*H) (by omega) d.val l hSw⟩
      rw [←hMatch] at hh
      exact (Finset.mem_filter.mp hh).1
    have hEq:=actualLiftGlobalOwnerUnique432 rank 4 A hA hGood S R hS hR q hD hRi
    apply Subtype.ext
    exact actualPeriodicIdLiftInjective432 d.val C l k (hEq.trans hRlift)
  · intro c d z hz hd
    obtain ⟨x,t,hA,hGood,hWin,hMatch,_,_,_⟩:=queryFacts z
    let q:=periodicPointShift432 n z t
    let A:=periodicWindowParents432 cubes x (40*H)
    let B:=actualLiftDescend432 rank 5 A
    obtain ⟨k,hC⟩:=(periodicContainsShiftIff432 c.val z t).mpr hz
    obtain ⟨l,hD⟩:=(periodicInteriorShiftIff432 d.val z t).mpr hd
    let C:=shiftRect432 (standardRectLift432 c.val) (periodShiftVector432 n k)
    let R:=shiftRect432 (standardRectLift432 d.val) (periodShiftVector432 n l)
    have inB:∀P:Cell,∀j:Index,
        contains (shiftRect432 (standardRectLift432 P.val) (periodShiftVector432 n j)) q → 
        shiftRect432 (standardRectLift432 P.val) (periodShiftVector432 n j)∈B:=by
      intro P j hp
      have hM:=commonPoint_meets hWin hp
      have hmem:shiftRect432 (standardRectLift432 P.val) (periodShiftVector432 n j)∈
          periodicWindowParents432 allCells x (20*H):=
        Finset.mem_biUnion.mpr ⟨P.val,P.property,
          periodicWindowLiftComplete432 x (20*H) (by omega) P.val j hM⟩
      rw [←hMatch] at hmem
      exact (Finset.mem_filter.mp hmem).1
    have hLower:=actualLiftCellClosureOwner432 rank 4 A hA hGood C R (inB c k hC)
      (inB d l (relInterior_contains R q hD)) q hC hD
    refine ⟨actualPeriodicLowerFromLift432 c.val d.val k l hLower.1,?_⟩
    intro hne
    have hRD:R≠C:=by
      intro hEq
      exact hne (Subtype.ext (actualPeriodicIdLiftInjective432 d.val c.val l k hEq))
    simpa [R,C,dim,shiftRectActive432] using hLower.2 hRD

#print axioms actualOriginalPeriodicStratification432
end
end XuGap.ActualRepairRectCuts432
