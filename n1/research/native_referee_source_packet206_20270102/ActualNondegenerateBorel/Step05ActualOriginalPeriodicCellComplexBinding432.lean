import Step05ActualOriginalPeriodicRectCoherence432
import ActualOldNativeScheduledPairBorel432
import Mathlib.Tactic

/-! Literal periodic cell list -> actual native CellComplex interface.
Use exact midpoint/face geometry, not arbitrary closure sets.
Depends on the proved-in-math periodic local-window receipt,
still needs whole-period native registration. Stage with the patched
nondegenerate faceWhole source. -/
namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualRepairInstructionOrbit851
 ActualRepairReferenceCell851 ActualGeneratedSeedGeometry851 ActualReplicaParent851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

abbrev QPoint432:=Fin 4 → ℚ

def periodicPointShift432 (n:ℕ)(x:QPoint432)(k:Index):QPoint432:=
  fun j=>x j+((periodShiftVector432 n k j:ℤ):ℚ)

def periodicRectContains432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432):Prop:=
  ∃k:Index,contains (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)) x

def periodicRectInterior432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432):Prop:=
  ∃k:Index,relInterior (shiftRect432 (standardRectLift432 P) (periodShiftVector432 n k)) x

theorem periodicInteriorContains432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432)
    (h:periodicRectInterior432 P x):periodicRectContains432 P x:=by
  obtain ⟨k,hk⟩:=h
  exact ⟨k,relInterior_contains _ _ hk⟩

theorem periodicContainsShift432 {H:ℕ}(P:PeriodicRect432 n H)(x:QPoint432)(t:Index)
    (h:periodicRectContains432 P x):
    periodicRectContains432 P (periodicPointShift432 n x t):=by
  obtain ⟨k,hk⟩:=h
  refine ⟨k+t,?_⟩
  intro j
  have hh:=hk j
  simp only [shiftRect432,periodicPointShift432,periodShiftVector432,Pi.add_apply,Int.cast_add,Int.cast_mul] at hh ⊢
  simp only [mul_add]
  constructor <;> linarith

def actualAxisUnit432 (j:Fin 4):Index:=fun i=>if i=j then 1 else 0

def actualStoredLinkMid432 (e:ActualFiniteSU2OverlapU01.Link n):QPoint432:=
  fun j=>(actualSiteLift432 (toNativeSite e.1) j:ℚ)+(actualAxisUnit432 e.2 j:ℚ)/2

def actualFaceCenter432 (x:ActualFiniteSU2OverlapU01.Site n)(i j:Fin 4):QPoint432:=
  fun a=>(actualSiteLift432 (toNativeSite x) a:ℚ)+(actualAxisUnit432 i a:ℚ)/2+
    (actualAxisUnit432 j a:ℚ)/2

def actualLiftedLinkMid432 (x:Index)(i:Fin 4):QPoint432:=
  fun j=>(x j:ℚ)+(actualAxisUnit432 i j:ℚ)/2

theorem actualStoredMidLift432 (x:ActualFiniteSU2OverlapU01.Site n)(i:Fin 4):
    actualStoredLinkMid432 (x,i)=actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)) i:=rfl

/-- Integer interval containing a midpoint contains both actual
unit endpoints. -/
theorem integralHalfPointWhole432 (a b z:ℤ)
    (h:(a:ℚ)≤(z:ℚ)+1/2∧(z:ℚ)+1/2≤(b:ℚ)):
    a≤z∧z+1≤b:=by
  constructor
  · by_contra! h'
    have hh:z+1≤a:=by omega
    have hq:(z:ℚ)+1≤(a:ℚ):=by exact_mod_cast hh
    linarith [h.1]
  · by_contra! h'
    have hh:b≤z:=by omega
    have hq:(b:ℚ)≤(z:ℚ):=by exact_mod_cast hh
    linarith [h.2]

theorem actualLiftedLinkWhole432 (P:Rect)(x:Index)(i:Fin 4)
    (h:contains P (actualLiftedLinkMid432 x i)):
    contains P (fun j=>(x j:ℚ))∧
      contains P (fun j=>((x j+actualAxisUnit432 i j:ℤ):ℚ)):=by
  constructor <;> intro j
  · change (P.lo j:ℚ) ≤ (x j:ℚ) ∧ (x j:ℚ) ≤ (P.hi j:ℚ)
    have hj:=h j
    by_cases he:j=i
    · subst j
      have hfull:=integralHalfPointWhole432 (P.lo i) (P.hi i) (x i) (by simpa [actualLiftedLinkMid432,actualAxisUnit432] using hj)
      have hh:x i≤P.hi i:=by omega
      exact ⟨by exact_mod_cast hfull.1,by exact_mod_cast hh⟩
    · simpa [actualLiftedLinkMid432,actualAxisUnit432,he] using hj
  · change (P.lo j:ℚ)≤((x j+actualAxisUnit432 i j:ℤ):ℚ)∧((x j+actualAxisUnit432 i j:ℤ):ℚ)≤(P.hi j:ℚ)
    have hj:=h j
    by_cases he:j=i
    · subst j
      have hfull:=integralHalfPointWhole432 (P.lo i) (P.hi i) (x i) (by simpa [actualLiftedLinkMid432,actualAxisUnit432] using hj)
      have hh:P.lo i≤x i+1:=by omega
      simp only [actualAxisUnit432,if_true]
      exact ⟨by exact_mod_cast hh,by exact_mod_cast hfull.2⟩
    · simpa [actualLiftedLinkMid432,actualAxisUnit432,he] using hj

/-- True face center yields all four original stored edge midpoints,
before canonical wrapping. Both positive axis intervals are covered. -/
theorem actualLiftedFaceFourMidpoints432 (P:Rect)(x:ActualFiniteSU2OverlapU01.Site n)(i j:Fin 4)(hne:i≠j)
    (h:contains P (actualFaceCenter432 x i j)):
    contains P (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)) i) ∧
    contains P (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i) j) ∧
    contains P (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 j) i) ∧
    contains P (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)) j):=by
  have axis:∀a:Fin 4,(a=i∨a=j) → 
      P.lo a≤actualSiteLift432 (toNativeSite x) a ∧ actualSiteLift432 (toNativeSite x) a+1≤P.hi a:=by
    intro a ha
    have hh:=h a
    rcases ha with rfl|rfl
    · apply integralHalfPointWhole432
      simpa [actualFaceCenter432,actualAxisUnit432,hne] using hh
    · apply integralHalfPointWhole432
      simpa [actualFaceCenter432,actualAxisUnit432,Ne.symm hne] using hh
  have other:∀a:Fin 4,a≠i → a≠j → 
      (P.lo a:ℚ)≤(actualSiteLift432 (toNativeSite x) a:ℚ)∧
      (actualSiteLift432 (toNativeSite x) a:ℚ)≤(P.hi a:ℚ):=by
    intro a hi hj
    simpa [actualFaceCenter432,actualAxisUnit432,hi,hj] using h a
  have allMiddle:∀(z:QPoint432),
      (∀a,a=i∨a=j → (actualSiteLift432 (toNativeSite x) a:ℚ)≤z a∧z a≤(actualSiteLift432 (toNativeSite x) a:ℚ)+1) → 
      (∀a,a≠i → a≠j → z a=(actualSiteLift432 (toNativeSite x) a:ℚ)) → contains P z:=by
    intro z hz hz' a
    by_cases ha:a=i∨a=j
    · have hAxis:=axis a ha
      have hL:(P.lo a:ℚ)≤(actualSiteLift432 (toNativeSite x) a:ℚ):=by exact_mod_cast hAxis.1
      have hU:((actualSiteLift432 (toNativeSite x) a:ℚ)+1)≤(P.hi a:ℚ):=by exact_mod_cast hAxis.2
      exact ⟨hL.trans (hz a ha).1,(hz a ha).2.trans hU⟩
    · have hi:a≠i:=fun hi=>ha (Or.inl hi)
      have hj:a≠j:=fun hj=>ha (Or.inr hj)
      rw [hz' a hi hj]
      exact other a hi hj
  refine ⟨allMiddle _ ?_ ?_,allMiddle _ ?_ ?_,allMiddle _ ?_ ?_,allMiddle _ ?_ ?_⟩
  all_goals first
    | (intro a ha; rcases ha with rfl|rfl <;>
        simp only [actualLiftedLinkMid432,actualAxisUnit432,hne,Ne.symm hne,Pi.add_apply,Int.cast_add,if_true,if_false,Int.cast_one,Int.cast_zero] <;>
        constructor <;> linarith; done)
    | (intro a hi hj; simp [actualLiftedLinkMid432,actualAxisUnit432,hi,hj,Pi.add_apply,Int.cast_add]; done)

/-- The canonical integer lift of the actual advanced site differs
from the immediate lifted successor by one integral period vector. -/
theorem actualAdvanceLiftPeriod432 (x:ActualFiniteSU2OverlapU01.Site n)(i:Fin 4):
    ∃k:Index,actualSiteLift432 (toNativeSite (ActualFiniteSU2OverlapU01.advance x i))=
      actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i+periodShiftVector432 n k:=by
  have hproj:∀j,((actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i) j:ZMod n)=
      (actualSiteLift432 (toNativeSite (ActualFiniteSU2OverlapU01.advance x i)) j:ZMod n):=by
    intro j
    have h1:=congrFun (actualSiteLiftProjection432 (toNativeSite x)) j
    have h2:=congrFun (actualSiteLiftProjection432 (toNativeSite (ActualFiniteSU2OverlapU01.advance x i))) j
    change (actualSiteLift432 (toNativeSite x) j:ZMod n)=toNativeSite x j at h1
    change (actualSiteLift432 (toNativeSite (ActualFiniteSU2OverlapU01.advance x i)) j:ZMod n)=
      toNativeSite (ActualFiniteSU2OverlapU01.advance x i) j at h2
    simp only [Pi.add_apply,Int.cast_add,h1,h2,toNativeSite]
    rw [coordAdvance]
    by_cases he:j=i
    · subst j
      simp [actualAxisUnit432,Fin.val_add,ZMod.natCast_mod,Nat.cast_add]
    · simp [actualAxisUnit432,he,Ne.symm he]
  have hdiv:∀j,(n:ℤ)∣actualSiteLift432 (toNativeSite (ActualFiniteSU2OverlapU01.advance x i)) j-
      (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i) j:=fun j=>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hproj j)
  choose k hk using hdiv
  refine ⟨k,?_⟩
  funext j
  change actualSiteLift432 (toNativeSite (ActualFiniteSU2OverlapU01.advance x i)) j=
    (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i) j+(n:ℤ)*k j
  linarith [hk j]

theorem actualPeriodicFaceFourMidpoints432 {H:ℕ}(P:PeriodicRect432 n H)
    (x:ActualFiniteSU2OverlapU01.Site n)(i j:Fin 4)(hne:i≠j)(h:periodicRectContains432 P (actualFaceCenter432 x i j)):
    periodicRectContains432 P (actualStoredLinkMid432 (x,i)) ∧
    periodicRectContains432 P (actualStoredLinkMid432 (ActualFiniteSU2OverlapU01.advance x i,j)) ∧
    periodicRectContains432 P (actualStoredLinkMid432 (ActualFiniteSU2OverlapU01.advance x j,i)) ∧
    periodicRectContains432 P (actualStoredLinkMid432 (x,j)):=by
  obtain ⟨k,hk⟩:=h
  obtain ⟨h1,h2,h3,h4⟩:=actualLiftedFaceFourMidpoints432 _ x i j hne hk
  obtain ⟨t,ht⟩:=actualAdvanceLiftPeriod432 x i
  obtain ⟨u,hu⟩:=actualAdvanceLiftPeriod432 x j
  refine ⟨⟨k,h1⟩,?_,?_,⟨k,h4⟩⟩
  · rw [actualStoredMidLift432,ht]
    have h2':periodicRectContains432 P
      (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i) j):=⟨k,h2⟩
    have hs:=periodicContainsShift432 P _ t h2'
    have he:actualLiftedLinkMid432
        (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i+periodShiftVector432 n t) j=
        periodicPointShift432 n (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 i) j) t:=by
      funext a
      simp [actualLiftedLinkMid432,periodicPointShift432,Pi.add_apply,Int.cast_add]
      ring
    rw [he];exact hs
  · rw [actualStoredMidLift432,hu]
    have h3':periodicRectContains432 P
      (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 j) i):=⟨k,h3⟩
    have hs:=periodicContainsShift432 P _ u h3'
    have he:actualLiftedLinkMid432
        (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 j+periodShiftVector432 n u) i=
        periodicPointShift432 n (actualLiftedLinkMid432 (actualSiteLift432 (toNativeSite x)+actualAxisUnit432 j) i) u:=by
      funext a
      simp [actualLiftedLinkMid432,periodicPointShift432,Pi.add_apply,Int.cast_add]
      ring
    rw [he];exact hs

/-- Exact original type: actual finite torus retained cells, never
externally specified arbitrary PCell type for this binding. -/
abbrev ActualPeriodicCell432 {H:ℕ}(r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (originalCubes:Finset (PeriodicRect432 n H)):Type:=
  ↥(actualDescendingCells432 r a 5 originalCubes)

section
variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "PCell" => ActualPeriodicCell432 r a originalCubes

/-- The exact pending periodic lift-registration source. Mathematical
proof is the actual local B40H → B20H pass equivalence, not an arbitrary
cell model. Explicit pending hypotheses here until native proof. -/
structure ActualPeriodicStratificationReceipt432:Prop where
  owner:∀x:QPoint432,∃! c:PCell,periodicRectInterior432 c.val x
  lower:∀c d:PCell,∀x,periodicRectContains432 c.val x → 
    periodicRectInterior432 d.val x → 
    (∀y,periodicRectContains432 d.val y → periodicRectContains432 c.val y) ∧
    (d≠c → dim (standardRectLift432 d.val)<dim (standardRectLift432 c.val))

def actualCellOfPoint432 (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (x:QPoint432):PCell:=Classical.choose (G.owner x).exists

theorem actualCellOfPointInterior432 (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (x:QPoint432):periodicRectInterior432
      (actualCellOfPoint432 r a originalCubes G x).val x:=
  Classical.choose_spec (G.owner x).exists

def actualPeriodicCellClosure432 (c:PCell):Finset (ActualFiniteSU2OverlapU01.Link n):=by
  classical
  exact Finset.univ.filter (fun e=>periodicRectContains432 c.val (actualStoredLinkMid432 e))

def actualPeriodicCellComplex432 (G:ActualPeriodicStratificationReceipt432 r a originalCubes):
    CellComplex (n:=n) (Cell:=PCell):=by
  classical
  let owns:ActualFiniteSU2OverlapU01.Link n → PCell:=fun e=>
    actualCellOfPoint432 r a originalCubes G (actualStoredLinkMid432 e)
  let face:ActualFiniteSU2OverlapU01.Site n → Fin 4 → Fin 4 → PCell:=fun x i j=>
    if i=j then owns (x,i) else actualCellOfPoint432 r a originalCubes G (actualFaceCenter432 x i j)
  refine ⟨owns,actualPeriodicCellClosure432 r a originalCubes,?_,?_,face,?_⟩
  · intro e
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      periodicInteriorContains432 _ _ (actualCellOfPointInterior432 r a originalCubes G _)⟩
  · intro c e he f hf
    have hc:periodicRectContains432 c.val (actualStoredLinkMid432 e):=(Finset.mem_filter.mp he).2
    have hOwn:=actualCellOfPointInterior432 r a originalCubes G (actualStoredLinkMid432 e)
    have hLower:=(G.lower c (owns e) (actualStoredLinkMid432 e) hc hOwn).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLower _ (Finset.mem_filter.mp hf).2⟩
  · intro x i j hne
    simp only [face,if_neg hne]
    have hCenter:=periodicInteriorContains432 _ _
      (actualCellOfPointInterior432 r a originalCubes G (actualFaceCenter432 x i j))
    obtain ⟨h1,h2,h3,h4⟩:=actualPeriodicFaceFourMidpoints432 _ x i j hne hCenter
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,h4⟩⟩

def actualPeriodicDimensionRank432 (c:PCell):ℕ:=dim (standardRectLift432 c.val)

theorem actualPeriodicDimensionRankLower432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (c:PCell)(e:ActualFiniteSU2OverlapU01.Link n)
    (he:e∈(actualPeriodicCellComplex432 r a originalCubes G).closure c)
    (hne:(actualPeriodicCellComplex432 r a originalCubes G).owns e≠c):
    actualPeriodicDimensionRank432 r a originalCubes ((actualPeriodicCellComplex432 r a originalCubes G).owns e)<
      actualPeriodicDimensionRank432 r a originalCubes c:=by
  classical
  have hc:periodicRectContains432 c.val (actualStoredLinkMid432 e):=(Finset.mem_filter.mp he).2
  have ho:=actualCellOfPointInterior432 r a originalCubes G (actualStoredLinkMid432 e)
  exact (G.lower c _ _ hc ho).2 hne

end
#print axioms actualPeriodicFaceFourMidpoints432
#print axioms actualPeriodicCellComplex432
#print axioms actualPeriodicDimensionRankLower432
end
end XuGap.ActualRepairRectCuts432
