import Step05ActualPhysicalAssignmentDifferencePreSum432
import ActualFirstThreeListBranchAssignmentsPreSum432

/-! Literal complete three-list positive assignment difference on
the original shared physical O/C shapes, fixed actual raw, inherited and
comparison symbols. This is a chronological pre-sum leaf before
graph/log multiplication, not merely signed W output stability. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
open OriginalActualRectangularThreeListContraction948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}

def actualCompleteWeightedPhysicalAssignmentDifference432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comparison:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h:ℝ):ℝ:=
  ∑ A:Finset (Slot N),∑ B:Finset (SignedSlot (Slot N)),∑ D:Finset (SignedSlot (Slot N)),
    (h^(actualThreeListBranchWord A B D).length*
      ‖actualThreeListBranchScalar raw old comparison A B D‖)*
    actualPhysicalAssignmentDifferencePreSum432 (actualThreeListBranchKey A B D)
      O C oP oM cP cM h

theorem actualCompleteWeightedPhysicalAssignmentDifference_cap432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comparison:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h t s b:ℝ)
    (hh:0<h)(ht:1≤t)(hb:0<b)(hs:0≤s)
    (hO:actualPhysicalPathDifferenceRow432 O oP oM t s)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C):
    let r:=s+2*(Real.sqrt b/h)
    t*actualCompleteWeightedPhysicalAssignmentDifference432 raw old comparison
      O C oP oM cP cM h≤
      actualInputExteriorRadius (h*r) (actualWholeRawCentered N raw)*
      actualInputExteriorRadius (h*r) old*
      actualInputExteriorRadius (h*r) (actualWholeComparisonSymbol comparison):=by
  classical
  intro r
  unfold actualCompleteWeightedPhysicalAssignmentDifference432 actualInputExteriorRadius
  conv_lhs=>simp_rw [Finset.mul_sum]
  calc
    _≤∑A:Finset (Slot N),∑B:Finset (SignedSlot (Slot N)),∑D:Finset (SignedSlot (Slot N)),
      ((h*r)^(actualThreeListBranchWord A B D).length*
        ‖actualThreeListBranchScalar raw old comparison A B D‖):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro D _
      have hbnd:=actualPhysicalAssignmentDifferencePreSum_cap432
        (actualThreeListBranchKey A B D) O C oP oM cP cM h t s b hh ht hb hO hC hOw hCw
      have he:t*((h^(actualThreeListBranchWord A B D).length*
          ‖actualThreeListBranchScalar raw old comparison A B D‖)*
          actualPhysicalAssignmentDifferencePreSum432
            (actualThreeListBranchKey A B D) O C oP oM cP cM h)=
          (h^(actualThreeListBranchWord A B D).length*
            ‖actualThreeListBranchScalar raw old comparison A B D‖)*
          (t*actualPhysicalAssignmentDifferencePreSum432
            (actualThreeListBranchKey A B D) O C oP oM cP cM h):=by ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left hbnd (by positivity)).trans_eq (by rw [mul_pow];ring)
    _=_:=by
      simp_rw [actualThreeListBranchWord_length,actualThreeListBranchScalar,norm_mul,pow_add]
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCompleteWeightedPhysicalAssignmentDifference_cap432
