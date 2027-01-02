import TargetThinGluino.Clipping

/-! A bound before using the regulator. The factor one half cancels the sum of the identity and the signed entry. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open Filter Topology

attribute [local instance] YM.CF.opCStarAlgebra

theorem sign_norm (A : FieldOp N) : ‖cfc Real.sign A‖ ≤ 1 := by
  refine norm_cfc_le zero_le_one (fun x _ => ?_)
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [Real.sign_of_neg hx]; simp
  · subst x; simp
  · rw [Real.sign_of_pos hx]; simp

theorem dirac_entry (U : Links N) (i j : Component N) : ‖dirac U i j‖ ≤ 1 := by
  let A : FieldOp N := cfc Real.sign (hermitianWilson (opposite N) (fermionLinks U))
  have a : ‖(1 : FieldOp N) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have b : ‖(onSpin gammaFive * A : FieldOp N) i j‖ ≤ 1 := by
    rw [chirality_mul]
    exact (YM.CF.norm_entry A i j).trans (sign_norm _)
  change ‖((1/2:ℝ) • (1 + onSpin gammaFive * A) : FieldOp N) i j‖ ≤ _
  rw [Matrix.smul_apply, norm_smul, Matrix.add_apply]
  have q := (norm_add_le _ _).trans (add_le_add a b)
  norm_num
  linarith

end
end TargetThinGluino

#print axioms TargetThinGluino.sign_norm
#print axioms TargetThinGluino.dirac_entry
