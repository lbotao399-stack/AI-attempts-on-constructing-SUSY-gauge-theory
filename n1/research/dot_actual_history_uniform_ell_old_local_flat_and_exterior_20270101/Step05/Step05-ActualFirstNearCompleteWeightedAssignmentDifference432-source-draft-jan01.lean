import Step05ActualFirstNearPhysicalAssignmentDifferencePreSum432
import Step05ActualCompleteWeightedPhysicalAssignmentDifference432
import Mathlib.Tactic

/-! Complete actual raw/inherited/comparison branch difference
pre-sum: true branch-dependent near set but one uniform physical
seed-slot cap. No separate outgoing h or output multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}

theorem actualFirstNearCompleteWeightedPhysicalAssignmentDifference432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comparison:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h t B b:ℝ)
    (hh:0<h)(ht:1≤t)(hb:0<b)(hB:1≤B)(Q:ℕ)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C)
    (hbranch:∀(A:Finset (Slot N))(D E:Finset (SignedSlot (Slot N))),
      let key:=actualThreeListBranchKey A D E
      ∃(near:Finset (Fin (actualThreeListBranchWord A D E).length))
        (s:Fin (actualThreeListBranchWord A D E).length→ℝ),
        near.card≤Q ∧
        (∀i,∑q:OpenOccurrence key O i,
          actualOpenBasePrice432 key O oM i q+t*actualOpenDeltaPrice432 key O oP oM i q≤s i) ∧
        (∀i,s i+2*(Real.sqrt b/h)≤if i∈near then B else 1)):
    t*actualCompleteWeightedPhysicalAssignmentDifference432 raw old comparison
      O C oP oM cP cM h≤ B^Q*
      (actualInputExteriorRadius h (actualWholeRawCentered N raw)*
        actualInputExteriorRadius h old*
        actualInputExteriorRadius h (actualWholeComparisonSymbol comparison)):=by
  classical
  unfold actualCompleteWeightedPhysicalAssignmentDifference432 actualInputExteriorRadius
  conv_lhs=>simp_rw [Finset.mul_sum]
  calc
    _≤∑A:Finset (Slot N),∑D:Finset (SignedSlot (Slot N)),∑E:Finset (SignedSlot (Slot N)),
      (h^(actualThreeListBranchWord A D E).length*
        ‖actualThreeListBranchScalar raw old comparison A D E‖)*B^Q:=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro D _
      apply Finset.sum_le_sum
      intro E _
      obtain ⟨near,s,hQ,hO,hslot⟩:=hbranch A D E
      have hbnd:=actualFirstNearPhysicalAssignmentDifferencePreSum432
        (actualThreeListBranchKey A D E) O C oP oM cP cM h t B b
        hh ht hb near s hO hC hOw hCw hslot
      have hpow:B^near.card≤B^Q:=pow_le_pow_right₀ hB hQ
      rw [mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (hbnd.trans hpow) (by positivity)
    _=(∑A:Finset (Slot N),∑D:Finset (SignedSlot (Slot N)),∑E:Finset (SignedSlot (Slot N)),
      h^(actualThreeListBranchWord A D E).length*
        ‖actualThreeListBranchScalar raw old comparison A D E‖)*B^Q:=by
      simp_rw [Finset.sum_mul]
    _=_:=by
      rw [mul_comm _ (B^Q)]
      congr 1
      simp_rw [actualThreeListBranchWord_length,actualThreeListBranchScalar,norm_mul,pow_add]
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro D _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro E _
      ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNearCompleteWeightedPhysicalAssignmentDifference432
