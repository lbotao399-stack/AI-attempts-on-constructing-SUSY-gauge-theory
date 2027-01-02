import TargetThinAnnihilator.Tame
import TargetThinAnnihilator.Integrated
import TargetThinAnnihilator.Defect
import TargetThinGluino.JointBudget

/-! Insert the extra letters directly to the left of the original word. The gauge weight is included before taking absolute values. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
def physical (β : ℝ) (c : SU2 → ℝ) (A : Observable N) (U : Links N) :
    Grassmann N →ₗ[ℂ] ℂ where
  toFun P := (wilsonWeight β c U : ℂ) *
    berezinOn (gaussianOn (charge N * dirac U) * (P * A U))
  map_add' P Q := by rw [add_mul, mul_add, map_add, mul_add]
  map_smul' z P := by
    rw [smul_mul_assoc, mul_smul_comm, map_smul, mul_smul_comm]
    rfl

theorem physical_test (A : Observable N) (U : Links N) (l : List (Component N)) :
    physical β c A U (word l) = density β c (fun V => word l * A V) U := rfl

theorem physical_one (A : Observable N) (U : Links N) :
    physical β c A U 1 = density β c A U := by
  change (wilsonWeight β c U : ℂ) * berezinOn
    (gaussianOn (charge N * dirac U) * (1 * A U)) = _
  rw [one_mul]
  rfl

theorem physical_support (A : Observable N) (U : Links N)
    (h : physical β c A U ≠ 0) : wilsonWeight β c U ≠ 0 := by
  intro hz
  apply h
  apply LinearMap.ext
  intro P
  simp [physical, hz]

theorem physical_mask (A : Observable N) (U : Links N) (M : FieldOp N) :
    physical β c A U (gaussianOn (M - charge N * dirac U)) =
      (wilsonWeight β c U : ℂ) * berezinOn (gaussianOn M * A U) := by
  change (wilsonWeight β c U : ℂ) * berezinOn (gaussianOn (charge N * dirac U) *
    (gaussianOn (M - charge N * dirac U) * A U)) = _
  rw [← mul_assoc, ← gauss_sum, add_sub_cancel]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.physical
#print axioms TargetThinAnnihilator.physical_test
#print axioms TargetThinAnnihilator.physical_one
#print axioms TargetThinAnnihilator.physical_support
#print axioms TargetThinAnnihilator.physical_mask
