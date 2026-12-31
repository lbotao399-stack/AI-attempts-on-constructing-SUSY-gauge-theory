import ActualOldLaterInheritedAssignmentMassBound432
import ActualComparisonWholeWordRadius432

/-! Actual complete current positive assignment pre-sum
of one old external subset choice and one whole selected
Duhamel word, over EVERY genuine old/comparison basis and
current Wick choice. No extra output count, physical h
or field-dependent divisor. This is a fixed held-chart
source-family bound; actual all-chart root budgets remain. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualThreeListCompleteWick851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W:ActualOldResolvedWick432 N M Read)
local notation "OP" => (actualOldResolvedOpen432 N M W).bank
local notation "CP" => (actualOldResolvedPair432 N M W).bank

local instance (A C:Finset (SignedSlot (Slot N.val))):
    Fintype (ActualOldLaterInheritedWickAssignment432 W A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:SignedSlot (Slot M.val),Fintype (OP.Path (key i) out):=
      fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:ActualSlots (Slot N.val)):Fintype (CP.Path (key i) j):=
    CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

def actualOldLaterAllBasisAssignmentPreSum432
    (odd:Mark→Bool)(I:Finset Mark)(h:ℝ)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ)
    (G:OldInheritedExt432 M.val):ℝ:=
  ∑A:Finset (SignedSlot (Slot N.val)),∑C:Finset (SignedSlot (Slot N.val)),
    ∑d:ActualOldLaterInheritedWickAssignment432 W A C,
      actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O T W
        odd I h choices u A C d0 G d)

theorem actualOldLaterAllBasisAssignmentPreSum_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hO:PathRow OP s)(hC:PathRow CP b)
    (hOw:weightGEOne OP)(hCw:weightGEOne CP)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ)
    (G:OldInheritedExt432 M.val):
    let r:=h*s+2*Real.sqrt b
    actualOldLaterAllBasisAssignmentPreSum432 D R P O T W odd I h choices u d0 G≤
      ‖d0‖*actualExteriorL1 G*
      actualInputExteriorRadius r (actualOldChronologicalInheritedChoice432 odd
        (O.keys.map (T.entry D R P)) I choices)*
      actualInputExteriorRadius r (u.term.1 • actualComparisonCanonicalSymbol u.term.2):=by
  classical
  intro r
  unfold actualOldLaterAllBasisAssignmentPreSum432 actualInputExteriorRadius
  calc
    _≤∑A:Finset (SignedSlot (Slot N.val)),∑C:Finset (SignedSlot (Slot N.val)),
        ‖actualOutputCoefficient A (actualOldChronologicalInheritedChoice432 odd
          (O.keys.map (T.entry D R P)) I choices)‖*
        ‖actualOutputCoefficient C (u.term.1 • actualComparisonCanonicalSymbol u.term.2)‖*
        ‖d0‖*actualExteriorL1 G*r^(A.card+C.card):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro C _
      exact actualOldLaterInheritedAssignedMass_bound432 D R P O T W
        odd I h s b hh hb hO hC hOw hCw choices u A C d0 G
    _=_:=by
      simp_rw [pow_add,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro C _
      ring

end
end Step17Source.Occupied.Marked
