import TargetVacuumContinuation.Gap

/-! Recover the unitary sign of the periodic kernel from the original overlap average. -/

namespace TargetVacuumContinuation
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
variable {N : ℕ+}

/-- The Hermitian kernel, before applying the sign. -/
def herm (U : GaugeField N) : FieldOp N := onSpin gammaFive * periodicWilson U

theorem grading_unit :
    onSpin (N := N) gammaFive ∈ unitary (FieldOp N) := by
  have a : star (onSpin (N := N) gammaFive) = onSpin gammaFive := by
    rw [← spin_is, YM.CF.Lat.spin_adj]
    congr 1
    exact YM.CF.gradingAdj
  have b : onSpin (N := N) gammaFive * onSpin gammaFive = 1 := by
    rw [Paper.spin_mul, five_sq, Paper.spin_one]
  exact ⟨by rw [a, b], by rw [a, b]⟩

theorem sign_unit (U : GaugeField N) (h : Regular U) :
    cfc Real.sign (herm U) ∈ unitary _ := by
  obtain ⟨V, a, b, eq⟩ := periodic_form U h
  have e : onSpin gammaFive * cfc Real.sign (herm U) = V := by
    exact add_left_cancel (smul_right_injective (FieldOp N)
      (show (1 / 2 : ℝ) ≠ 0 by norm_num) eq)
  have h₁ : star (onSpin (N := N) gammaFive) ∈ unitary (FieldOp N) :=
    ⟨by rw [star_star]; exact grading_unit.2, by rw [star_star]; exact grading_unit.1⟩
  have v := (unitary (FieldOp N)).mul_mem h₁ (show V ∈ unitary _ from ⟨a,b⟩)
  rwa [← e, ← mul_assoc, grading_unit.1, one_mul] at v

theorem zero_away (U : GaugeField N) (h : Regular U) : (0 : ℝ) ∉ spectrum ℝ (herm U) :=
  kernel_ne (periodic_self U h) (sign_unit U h)

end
end TargetVacuumContinuation

#print axioms TargetVacuumContinuation.herm
#print axioms TargetVacuumContinuation.grading_unit
#print axioms TargetVacuumContinuation.sign_unit
#print axioms TargetVacuumContinuation.zero_away
