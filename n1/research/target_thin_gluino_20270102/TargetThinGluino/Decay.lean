import TargetThinGluino.Partner

/-! The bound combines the uniform entry estimate and the original overlap decay. Both hold with the exact opposite seam. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

attribute [local instance] YM.CF.opCStarAlgebra

theorem contact_entry (U : Links N) (i j : Component N) :
    ‖contact (charge N) (dirac U) i j‖ ≤ 1 := by
  rw [contact_norm]
  let A : FieldOp N := cfc Real.sign (hermitianWilson (opposite N) (fermionLinks U))
  have a : ‖(1 : FieldOp N) i (partner j)‖ ≤ 1 := by
    by_cases h : i = partner j <;> simp [Matrix.one_apply, h]
  have b : ‖(onSpin gammaFive * A : FieldOp N) i (partner j)‖ ≤ 1 := by
    rw [chirality_mul]
    exact (YM.CF.norm_entry A i (partner j)).trans (sign_norm _)
  have he : 1 - dirac U = (1/2:ℝ) • (1 - onSpin gammaFive * A : FieldOp N) := by
    change 1 - (1/2:ℝ) • (1 + onSpin gammaFive * A : FieldOp N) = _
    module
  rw [he, Matrix.smul_apply, norm_smul, Matrix.sub_apply]
  have q := (norm_sub_le _ _).trans (add_le_add a b)
  norm_num
  linarith

def penalty (n : ℕ) : ℝ := min 1 (300 * (511/512:ℝ) ^ (n / 2))

theorem penalty_nonneg (n : ℕ) : 0 ≤ penalty n := by
  unfold penalty
  positivity

theorem penalty_anti : Antitone penalty := by
  intro m n h
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (Nat.div_le_div_right h)) (by norm_num))

theorem contact_decay (hc : IsCutoff c) (U : Links N) (hw : wilsonWeight β c U ≠ 0)
    (i j : Component N) :
    ‖contact (charge N) (dirac U) i j‖ ≤ penalty (distance i.1 j.1) := by
  refine le_min (contact_entry U i j) ?_
  by_cases e : i.1 = j.1
  · refine (contact_entry U i j).trans ?_
    have z : (Finset.univ.sup fun _ : Fin 4 => (0:ℕ)) = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun _ _ => le_rfl)
    simp [e, distance, z]
  have h : i ≠ partner j := fun z => e (show i.1 = (partner j).1 from congrArg Prod.fst z)
  rw [contact_norm, Matrix.sub_apply, Matrix.one_apply, if_neg h, zero_sub, norm_neg]
  exact (step02 (opposite N) (fermionLinks U)
    ((step03.2.2.1 β c hc).1 U hw)).2.2.2.2 i (partner j)

end
end TargetThinGluino

#print axioms TargetThinGluino.contact_entry
#print axioms TargetThinGluino.penalty
#print axioms TargetThinGluino.penalty_nonneg
#print axioms TargetThinGluino.penalty_anti
#print axioms TargetThinGluino.contact_decay
