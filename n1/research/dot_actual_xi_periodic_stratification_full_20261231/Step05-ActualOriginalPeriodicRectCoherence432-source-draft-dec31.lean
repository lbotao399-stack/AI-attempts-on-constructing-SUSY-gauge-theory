import Step05ActualOriginalRepairPeriodicCells432
import Step05ActualOriginalPeriodicColorCenters432
import Step05ActualOriginalRepairGenericCoverage432

/-! Exact finite periodic lift completeness/uniqueness and original
rank invariance. No periodic CellComplex registration asserted
until all descending incidence obligations replay. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

def periodShiftVector432 (n:ℕ)(k:Index):Index:=fun j=>(n:ℤ)*k j

theorem shiftRectSiteColorSet432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:Rect)(k:Index):
    rectOriginalColorSet432 r a (shiftRect432 P (periodShiftVector432 n k))=
      rectOriginalColorSet432 r a P:=by
  classical
  let t:=periodShiftVector432 n k
  let Q:=shiftRect432 P t
  ext c
  constructor
  · intro h
    obtain ⟨u,_,hcol⟩:=Finset.mem_image.mp h
    let v:RectSites P:=fun j=>⟨(u j).val-t j,by
      have hu:=Finset.mem_Icc.mp (u j).property
      change P.lo j+t j≤(u j).val ∧ (u j).val≤P.hi j+t j at hu
      exact Finset.mem_Icc.mpr (by omega)⟩
    have hproj:nativeDisplacement (n:=n) (rectSiteIndex Q u)=
      nativeDisplacement (rectSiteIndex P v):=by
      funext j
      change ((u j).val:ZMod n)=(((u j).val-t j:ℤ):ZMod n)
      simp [t,periodShiftVector432,Int.cast_sub,Int.cast_mul]
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by
      rw [←actualOriginalPeriodicColor432 r a _ _ hproj];exact hcol⟩
  · intro h
    obtain ⟨v,_,hcol⟩:=Finset.mem_image.mp h
    let u:RectSites Q:=fun j=>⟨(v j).val+t j,by
      have hv:=Finset.mem_Icc.mp (v j).property
      apply Finset.mem_Icc.mpr
      change P.lo j+t j≤(v j).val+t j ∧ (v j).val+t j≤P.hi j+t j
      omega⟩
    have hproj:nativeDisplacement (n:=n) (rectSiteIndex Q u)=
      nativeDisplacement (rectSiteIndex P v):=by
      funext j
      change (((v j).val+t j:ℤ):ZMod n)=((v j).val:ZMod n)
      simp [t,periodShiftVector432,Int.cast_add,Int.cast_mul]
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,by
      rw [actualOriginalPeriodicColor432 r a _ _ hproj];exact hcol⟩

theorem actualPeriodicRankShift432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (P:Rect)(k:Index):
    rectOriginalRank432 r a (shiftRect432 P (periodShiftVector432 n k))=
      rectOriginalRank432 r a P:=by
  unfold rectOriginalRank432
  rw [shiftRectSiteColorSet432]

theorem standardLoBounds432 {H:ℕ}(P:PeriodicRect432 n H)(j:Fin 4):
    0≤(standardRectLift432 P).lo j ∧ (standardRectLift432 P).lo j<(n:ℤ):=by
  change 0≤((P.1 j).val:ℤ) ∧ ((P.1 j).val:ℤ)<(n:ℤ)
  exact ⟨by positivity,by exact_mod_cast ZMod.val_lt (P.1 j)⟩

theorem standardWidthBound432 {H:ℕ}(P:PeriodicRect432 n H)(j:Fin 4):
    (standardRectLift432 P).hi j-(standardRectLift432 P).lo j≤(4*H:ℤ):=by
  change ((P.1 j).val:ℤ)+((P.2 j).val:ℤ)-((P.1 j).val:ℤ)≤(4*H:ℤ)
  have hb:((P.2 j).val:ℤ)≤(4*H:ℤ):=by exact_mod_cast Nat.le_of_lt_succ (P.2 j).isLt
  omega

/-- With n>8H, if the standard representatives meet after a
period shift, the shift is literally in the enumerated {-1,0,1}
range. This uses both width bounds, not a shortest path assumption. -/
theorem actualMeetingPeriodShiftRange432 {H:ℕ}(hlarge:8*H<n)
    (P Q:PeriodicRect432 n H)(k:Index)
    (h:meets (standardRectLift432 P)
      (shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n k))):
    ∀j,-1≤k j∧k j≤1:=by
  intro j
  let A:=standardRectLift432 P
  let B:=standardRectLift432 Q
  have hp:=standardLoBounds432 P j
  have hq:=standardLoBounds432 Q j
  have hwP:=standardWidthBound432 P j
  have hwQ:=standardWidthBound432 Q j
  have hN:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hH:(8*H:ℤ)<(n:ℤ):=by exact_mod_cast hlarge
  have hm:=h j
  change A.lo j≤B.hi j+(n:ℤ)*k j ∧
    B.lo j+(n:ℤ)*k j≤A.hi j at hm
  change 0≤A.lo j ∧ A.lo j<(n:ℤ) at hp
  change 0≤B.lo j ∧ B.lo j<(n:ℤ) at hq
  change A.hi j-A.lo j≤(4*H:ℤ) at hwP
  change B.hi j-B.lo j≤(4*H:ℤ) at hwQ
  constructor
  · by_contra! hneg
    have hk:k j≤-2:=by omega
    have hmul:(n:ℤ)*k j≤(n:ℤ)*(-2):=mul_le_mul_of_nonneg_left hk hN.le
    linarith
  · by_contra! hpos
    have hk:2≤k j:=by omega
    have hmul:(n:ℤ)*2≤(n:ℤ)*k j:=mul_le_mul_of_nonneg_left hk hN.le
    linarith

theorem actualLocalLiftCompleteness432 {H:ℕ}(hlarge:8*H<n)
    (P Q:PeriodicRect432 n H)(k:Index)
    (h:meets (standardRectLift432 P)
      (shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n k))):
    shiftRect432 (standardRectLift432 Q) (periodShiftVector432 n k)
      ∈periodicLocalLifts432 P Q:=by
  classical
  have hk:=actualMeetingPeriodShiftRange432 hlarge P Q k h
  let a:Fin 4→Fin 3:=fun j=>⟨(k j+1).toNat,by
    have hh:=hk j
    omega⟩
  have he:(fun j=>(n:ℤ)*(((a j).val:ℤ)-1))=periodShiftVector432 n k:=by
    funext j
    unfold a periodShiftVector432
    rw [Int.toNat_of_nonneg (by have hh:=hk j;omega)]
    ring
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨a,Finset.mem_univ _,by rw [he]⟩,h⟩

theorem actualMeetingLiftUnique432 {H:ℕ}(hlarge:8*H<n)
    (P Q:PeriodicRect432 n H)(k l:Index)
    (hk:meets (standardRectLift432 P) (shiftRect432
      (standardRectLift432 Q) (periodShiftVector432 n k)))
    (hl:meets (standardRectLift432 P) (shiftRect432
      (standardRectLift432 Q) (periodShiftVector432 n l))):k=l:=by
  funext j
  let A:=standardRectLift432 P
  let B:=standardRectLift432 Q
  have hP:=standardWidthBound432 P j
  have hQ:=standardWidthBound432 Q j
  have hN:0<(n:ℤ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hH:(8*H:ℤ)<(n:ℤ):=by exact_mod_cast hlarge
  have hm:=hk j
  have hn:=hl j
  change A.lo j≤B.hi j+(n:ℤ)*k j ∧
    B.lo j+(n:ℤ)*k j≤A.hi j at hm
  change A.lo j≤B.hi j+(n:ℤ)*l j ∧
    B.lo j+(n:ℤ)*l j≤A.hi j at hn
  change A.hi j-A.lo j≤(4*H:ℤ) at hP
  change B.hi j-B.lo j≤(4*H:ℤ) at hQ
  by_contra h
  rcases lt_or_gt_of_ne h with hkl|hlk
  · have hh:k j+1≤l j:=by omega
    have hh':(n:ℤ)*(k j+1)≤(n:ℤ)*l j:=mul_le_mul_of_nonneg_left hh hN.le
    rw [mul_add,mul_one] at hh'
    linarith
  · have hh:l j+1≤k j:=by omega
    have hh':(n:ℤ)*(l j+1)≤(n:ℤ)*k j:=mul_le_mul_of_nonneg_left hh hN.le
    rw [mul_add,mul_one] at hh'
    linarith

/-- Every normalized periodic ID has its exact original rectangle
as a translate of the standard lift, with the same side lengths. -/
theorem actualNormalizeRectLift432 (H:ℕ)(R:Rect)
    (hw:∀j,R.hi j-R.lo j≤(4*H:ℤ)):
    ∃k:Index,
      shiftRect432 (standardRectLift432 (normalizeRect432 (n:=n) H R hw))
        (periodShiftVector432 n k)=R:=by
  let P:=normalizeRect432 (n:=n) H R hw
  have hdiv:∀j,(n:ℤ)∣R.lo j-(standardRectLift432 P).lo j:=by
    intro j
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    change ((P.1 j).val:ZMod n)=(R.lo j:ZMod n)
    simp [P,normalizeRect432]
  choose k hk using hdiv
  refine ⟨k,?_⟩
  apply subrect_antisymm
  all_goals
    intro j
    have hlo:=hk j
    have hn0:0≤R.hi j-R.lo j:=sub_nonneg.mpr (R.ordered j)
    have hlen:(((P.2 j).val:ℕ):ℤ)=R.hi j-R.lo j:=by
      change ((R.hi j-R.lo j).toNat:ℤ)=R.hi j-R.lo j
      exact Int.toNat_of_nonneg hn0
    have hL:(shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)).lo j=R.lo j:=by
      change ((P.1 j).val:ℤ)+(n:ℤ)*k j=R.lo j
      change R.lo j-((P.1 j).val:ℤ)=(n:ℤ)*k j at hlo
      linarith
    have hU:(shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)).hi j=R.hi j:=by
      change ((P.1 j).val:ℤ)+((P.2 j).val:ℤ)+(n:ℤ)*k j=R.hi j
      change R.lo j-((P.1 j).val:ℤ)=(n:ℤ)*k j at hlo
      linarith
    simp only [hL,hU,le_refl,and_self]

/-- Actual rank strictness for meeting parents. Since each width
is <=4H, any two sites in meeting rectangles are within 8H in
the common lift. Equality of their actual proper colors therefore
means identical sites. Rank equality would make both endpoint
corners of either rectangle occur in the other. -/
theorem actualMeetingRankInjective432 (r H:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0<instructionLaw (384*r) a)(hH:8*H≤r)(P Q:Rect)
    (hP:∀j,P.hi j-P.lo j≤(4*H:ℤ))
    (hQ:∀j,Q.hi j-Q.lo j≤(4*H:ℤ))
    (hMeet:meets P Q)(hr:rectOriginalRank432 r a P=rectOriginalRank432 r a Q):P=Q:=by
  classical
  have hset:=rectRankEqColorSet432 r a P Q hr
  have common:∀u:RectSites P,∀v:RectSites Q,
      actualOriginalInstructionColor432 r a (rectSiteIndex P u)=
        actualOriginalInstructionColor432 r a (rectSiteIndex Q v)→
      rectSiteIndex P u=rectSiteIndex Q v:=by
    intro u v he
    by_contra hne
    have hnear:∀j,|rectSiteIndex Q v j-rectSiteIndex P u j|≤(r:ℤ):=by
      intro j
      have hu:=Finset.mem_Icc.mp (u j).property
      have hv:=Finset.mem_Icc.mp (v j).property
      have hm:=hMeet j
      have hp:=hP j
      have hq:=hQ j
      have hh:(8*H:ℤ)≤(r:ℤ):=by exact_mod_cast hH
      change |(v j).val-(u j).val|≤(r:ℤ)
      exact abs_le.mpr ⟨by omega,by omega⟩
    exact actualOriginalProperColor432 r a ha _ _ hnear (Ne.symm hne) he
  have fromP:∀u:RectSites P,∃v:RectSites Q,rectSiteIndex P u=rectSiteIndex Q v:=by
    intro u
    have hc:actualOriginalInstructionColor432 r a (rectSiteIndex P u)∈
      rectOriginalColorSet432 r a Q:=by
      rw [←hset]
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
    obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hc
    exact ⟨v,common u v hv.symm⟩
  have fromQ:∀v:RectSites Q,∃u:RectSites P,rectSiteIndex P u=rectSiteIndex Q v:=by
    intro v
    have hc:actualOriginalInstructionColor432 r a (rectSiteIndex Q v)∈
      rectOriginalColorSet432 r a P:=by
      rw [hset]
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
    obtain ⟨u,_,hu⟩:=Finset.mem_image.mp hc
    exact ⟨u,common u v hu⟩
  let plo:RectSites P:=fun j=>⟨P.lo j,Finset.mem_Icc.mpr ⟨le_rfl,P.ordered j⟩⟩
  let phi:RectSites P:=fun j=>⟨P.hi j,Finset.mem_Icc.mpr ⟨P.ordered j,le_rfl⟩⟩
  let qlo:RectSites Q:=fun j=>⟨Q.lo j,Finset.mem_Icc.mpr ⟨le_rfl,Q.ordered j⟩⟩
  let qhi:RectSites Q:=fun j=>⟨Q.hi j,Finset.mem_Icc.mpr ⟨Q.ordered j,le_rfl⟩⟩
  obtain ⟨vL,hvL⟩:=fromP plo
  obtain ⟨vU,hvU⟩:=fromP phi
  obtain ⟨uL,huL⟩:=fromQ qlo
  obtain ⟨uU,huU⟩:=fromQ qhi
  apply subrect_antisymm
  · intro j
    have hL:=congrFun hvL j
    have hU:=congrFun hvU j
    change P.lo j=(vL j).val at hL
    change P.hi j=(vU j).val at hU
    exact ⟨hL.symm ▸ (Finset.mem_Icc.mp (vL j).property).1,
      hU.symm ▸ (Finset.mem_Icc.mp (vU j).property).2⟩
  · intro j
    have hL:=congrFun huL j
    have hU:=congrFun huU j
    change (uL j).val=Q.lo j at hL
    change (uU j).val=Q.hi j at hU
    exact ⟨hL ▸ (Finset.mem_Icc.mp (uL j).property).1,
      hU ▸ (Finset.mem_Icc.mp (uU j).property).2⟩

#print axioms actualMeetingRankInjective432

#print axioms actualPeriodicRankShift432
#print axioms actualLocalLiftCompleteness432
#print axioms actualMeetingLiftUnique432
#print axioms actualNormalizeRectLift432
end
end XuGap.ActualRepairRectCuts432
