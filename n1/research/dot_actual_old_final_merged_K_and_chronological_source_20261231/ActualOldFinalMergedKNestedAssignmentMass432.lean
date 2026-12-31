import ActualOldFinalMergedKAssignedProduct432
import ActualPathAssignmentPostWickMass432

/-! Actual original final K nested choice ALL-output mass.
Each complete final K is one actual original old exterior
input; its reference assignments are expanded before the
signed sum. Positive finite product below is only a norm
majorant at one held chart, not a factorization of the
physical integral, or of the initial owner K operators. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read K:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))

local instance (A:Finset (SignedSlot (Slot N.val))):
    Fintype (ActualOldStartupReferenceAssignment432 W A):=by
  let key:=actualOldStartupComparisonKey432 A
  let O:=W.openBank.bank
  let C:=W.pairBank.bank
  letI (i:Fin _):Fintype (OpenOccurrence key O i):=by
    letI : ∀out:SignedSlot (Slot N.val),Fintype (O.Path (key i) out):=
      fun out=>O.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:ActualSlots (Slot N.val)):Fintype (C.Path (key i) j):=
    C.finite (key i) j
  unfold ActualOldStartupReferenceAssignment432 ActualPhysicalAssignment
  infer_instance

/-- Literal positive reference assignment mass after true
selected comparison basis, before the signed sum across
those bases or chosen Wick assignments. h=1 at this level. -/
def actualOldStartupReferencePreMass432
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):ℝ:=
  ∑A:Finset (SignedSlot (Slot N.val)),
    ‖actualOutputCoefficient A (actualOldSelectedDuhamelComparison432 R.regions J)‖ *
    actualWeightedPathAssignmentMass (actualOldStartupComparisonKey432 A)
      W.openBank.bank W.pairBank.bank 1

def actualOldFinalKPreMass432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):ℝ:=
  ‖actualOldFinalKSelectedCollar432 D P U hit i *
    Complex.exp (R i).compulsoryExponent.sum *
    ((R i).selectedDifferenceExponent.map (fun F=>Complex.exp F-1)).prod *
    (R i).originalDivisor‖ *
    actualOldStartupReferencePreMass432 W J (R i)

/-- Exact all-output absolute price over the original
same-level selected reference assignment at one final K.
This uses the existing actual assigned vector mass theorem,
not a bound on the already summed reference exterior. -/
theorem actualOldFinalKAssignedMassEq432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):
    (∑ c:ActualOldStartupKReferenceChoice432 W,
      actualExteriorL1 (actualOldFinalKReferenceAssignedValue432 D P W U hit J R i c))=
      actualOldFinalKPreMass432 D P W U hit J R i:=by
  classical
  rw [Fintype.sum_sigma]
  unfold actualOldFinalKReferenceAssignedValue432 actualOldStartupReferenceAssignedValue432
    actualOldFinalKPreMass432 actualOldStartupReferencePreMass432
  simp_rw [smul_smul,Step17Source.Occupied.HardTwo.actualExteriorL1_smul',
    norm_mul]
  simp_rw [←mul_assoc,←Finset.mul_sum,actualPathAssignmentVector_mass]

/-- Explicit positive nested source, summed through every
original chosen K record BEFORE the signed old-basis read.
Each factor is the actual all-target mass of that assignment.
The product of these masses majorizes the full ordered
exterior products; no independent law factorization. -/
def actualOldFinalKNestedPreMass432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    List K→ℝ
  | []=>1
  | i::is=>∑c:ActualOldStartupKReferenceChoice432 W,
    actualExteriorL1 (actualOldFinalKReferenceAssignedValue432 D P W U hit J R i c) *
      actualOldFinalKNestedPreMass432 U hit J R is

theorem actualOldFinalKNestedPreMassEq432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(is:List K):
    actualOldFinalKNestedPreMass432 D P W U hit J R is=
      (is.map (actualOldFinalKPreMass432 D P W U hit J R)).prod:=by
  classical
  induction is with
  | nil=>rfl
  | cons i is ih=>
    rw [actualOldFinalKNestedPreMass432,←Finset.sum_mul,
      actualOldFinalKAssignedMassEq432,ih,List.map_cons,List.prod_cons]

/-- The actual whole ordered merged K product's absolute
coefficient mass is bounded by the positive nested chosen
source mass. This is pointwise on a single held chart.
Original Gaussian and reference law are integrated once
only after this assignment-level price. -/
theorem actualOldFinalKProductMassLe432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    actualExteriorL1 (actualOldMergedKProduct432 D P U
      (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit)≤
    (P.keys.map (actualOldFinalKPreMass432 D P W U hit J R)).prod:=by
  classical
  have hkey:∀i:K,actualExteriorL1 (actualOldMergedKValue432 D P U
      (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit i)≤
      actualOldFinalKPreMass432 D P W U hit J R i:=by
    intro i
    rw [actualOldFinalKValue_eq_referenceChoiceSum432,
      ←actualOldFinalKAssignedMassEq432]
    exact Step17Source.Occupied.HardTwo.actualExteriorL1_sum' _
  unfold actualOldMergedKProduct432
  induction P.keys with
  | nil=>
    have he:actualOutputBasis (O:=SignedSlot (Slot N.val)) ∅=(1:OldInheritedExt432 N.val):=by
      simpa [openProduct] using actualSortedOpenBasis (O:=SignedSlot (Slot N.val)) [] (by simp)
    simp only [List.map_nil,List.prod_nil,←he]
    simp [actualExteriorL1,actualOutputCoefficient]
  | cons i is ih=>
    simp only [List.map_cons,List.prod_cons]
    exact (actualExteriorL1_mul_le _ _).trans
      (mul_le_mul (hkey i) ih (actualExteriorL1_nonneg _)
        ((actualExteriorL1_nonneg _).trans (hkey i)))

end
end Step17Source.Occupied.Marked
