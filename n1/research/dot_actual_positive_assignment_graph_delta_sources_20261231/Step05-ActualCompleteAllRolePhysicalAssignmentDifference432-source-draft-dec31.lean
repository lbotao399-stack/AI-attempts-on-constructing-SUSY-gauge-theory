import Step05ActualPhysicalScalarAssignmentDifference432
import Step05ActualCompleteWeightedPhysicalAssignmentDifference432

/-! Literal complete common-chart three-list raw/old/comparison
symbol coefficients AND O/C assignment matrices may vary. One reserve
on all source roles, before signed assignment summation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
open OriginalActualRectangularThreeListContraction948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualThreeListCompleteWick851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickGeneratedBase851
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualInputExteriorDeltaRadius432 {T:Type*}[LinearOrder T][Fintype T]
    (r t:ℝ)(F G:ExteriorAlgebra ℂ (T→₀ℂ)):ℝ:=
  ∑I:Finset T,r^I.card*(‖actualOutputCoefficient I G‖+
    t*‖actualOutputCoefficient I F-actualOutputCoefficient I G‖)

theorem actualThreeComplexFactorsReserve432
    (aP aM bP bM cP cM:ℂ)(t:ℝ)(ht:1≤t):
    t*‖aP*bP*cP-aM*bM*cM‖+‖aM*bM*cM‖≤
      (‖aM‖+t*‖aP-aM‖)*(‖bM‖+t*‖bP-bM‖)*(‖cM‖+t*‖cP-cM‖):=by
  let x:Fin 3→ℂ:=![aP,bP,cP]
  let y:Fin 3→ℂ:=![aM,bM,cM]
  have h:=actualFiniteProductDifferenceReserve432 (Finset.univ:Finset (Fin 3)) x y
    (fun i=>‖y i‖) (fun i=>‖x i-y i‖) t ht (fun _=>le_rfl) (fun _=>le_rfl)
  simp only [Fin.prod_univ_three,x,y,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Finset.mem_univ,Finset.prod_const_one,norm_mul] at h
  linarith

def actualCompleteAllRolePhysicalAssignmentDifference432
    (rawP rawM:Paper.Grassmann N)(oldP oldM:InheritedPhysicalExt N)
    (compP compM:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h:ℝ):ℝ:=
  ∑ A:Finset (Slot N),∑ B:Finset (SignedSlot (Slot N)),∑ D:Finset (SignedSlot (Slot N)),
    h^(actualThreeListBranchWord A B D).length*
      actualPhysicalScalarAssignmentDifferencePreSum432 (actualThreeListBranchKey A B D)
      O C oP oM cP cM h
        (actualThreeListBranchScalar rawP oldP compP A B D)
        (actualThreeListBranchScalar rawM oldM compM A B D)

theorem actualCompleteAllRolePhysicalAssignmentDifference_cap432
    (rawP rawM:Paper.Grassmann N)(oldP oldM:InheritedPhysicalExt N)
    (compP compM:List (List (PhysicalComparisonTerm (Slot N))))
    (O:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (C:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,O.Path i j→ℂ)(cP cM:∀i j,C.Path i j→ℂ)(h t s b:ℝ)
    (hh:0<h)(ht:1≤t)(hb:0<b)(hs:0≤s)
    (hO:actualPhysicalPathDifferenceRow432 O oP oM t s)
    (hC:actualPhysicalPathDifferenceRow432 C cP cM t b)
    (hOw:weightGEOne O)(hCw:weightGEOne C):
    let r:=s+2*(Real.sqrt b/h)
    t*actualCompleteAllRolePhysicalAssignmentDifference432 rawP rawM oldP oldM compP compM
      O C oP oM cP cM h≤
      actualInputExteriorDeltaRadius432 (h*r) t (actualWholeRawCentered N rawP) (actualWholeRawCentered N rawM)*
      actualInputExteriorDeltaRadius432 (h*r) t oldP oldM*
      actualInputExteriorDeltaRadius432 (h*r) t (actualWholeComparisonSymbol compP) (actualWholeComparisonSymbol compM):=by
  classical
  intro r
  have hr:0≤r:=by dsimp [r];positivity
  let x:=fun A:Finset (Slot N)=>‖actualOutputCoefficient A (actualWholeRawCentered N rawM)‖+
    t*‖actualOutputCoefficient A (actualWholeRawCentered N rawP)-actualOutputCoefficient A (actualWholeRawCentered N rawM)‖
  let y:=fun B:Finset (SignedSlot (Slot N))=>‖actualOutputCoefficient B oldM‖+
    t*‖actualOutputCoefficient B oldP-actualOutputCoefficient B oldM‖
  let z:=fun D:Finset (SignedSlot (Slot N))=>‖actualOutputCoefficient D (actualWholeComparisonSymbol compM)‖+
    t*‖actualOutputCoefficient D (actualWholeComparisonSymbol compP)-actualOutputCoefficient D (actualWholeComparisonSymbol compM)‖
  unfold actualCompleteAllRolePhysicalAssignmentDifference432 actualInputExteriorDeltaRadius432
  conv_lhs=>simp_rw [Finset.mul_sum]
  calc
    _≤∑A:Finset (Slot N),∑B:Finset (SignedSlot (Slot N)),∑D:Finset (SignedSlot (Slot N)),
      (h*r)^(actualThreeListBranchWord A B D).length*(x A*y B*z D):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro B _
      apply Finset.sum_le_sum
      intro D _
      let aP:=actualThreeListBranchScalar rawP oldP compP A B D
      let aM:=actualThreeListBranchScalar rawM oldM compM A B D
      have hscalar:t*‖aP-aM‖+‖aM‖≤x A*y B*z D:=by
        simpa [aP,aM,x,y,z,actualThreeListBranchScalar] using
          actualThreeComplexFactorsReserve432
            (actualOutputCoefficient A (actualWholeRawCentered N rawP))
            (actualOutputCoefficient A (actualWholeRawCentered N rawM))
            (actualOutputCoefficient B oldP) (actualOutputCoefficient B oldM)
            (actualOutputCoefficient D (actualWholeComparisonSymbol compP))
            (actualOutputCoefficient D (actualWholeComparisonSymbol compM)) t ht
      have hW:=actualPhysicalScalarAssignmentDifference_cap432
        (actualThreeListBranchKey A B D) O C oP oM cP cM h t s b aP aM
        hh ht hb hO hC hOw hCw
      have hm:0≤r^(actualThreeListBranchWord A B D).length:=pow_nonneg hr _
      rw [mul_left_comm t]
      apply (mul_le_mul_of_nonneg_left hW (pow_nonneg hh.le _)).trans
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscalar hm) (pow_nonneg hh.le _)).trans_eq
      rw [mul_pow];ring
    _=_:=by
      simp_rw [actualThreeListBranchWord_length,pow_add]
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro D _
      dsimp [x,y,z]
      ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualCompleteAllRolePhysicalAssignmentDifference_cap432
