import ChargeLimit.VertexSchur

/-! An elementary row test by a real sign vector, valid in every finite dimension. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.TraceBound

open Matrix
variable {J : Type} [Fintype J] {A B C : Matrix J J ℝ} {M : ℝ}

lemma act (h : rows A M) (hm : 0 ≤ M) (v : J → ℝ) : ‖A *ᵥ v‖ ≤ M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hm (norm_nonneg _))).mpr fun i => ?_
  rw [Real.norm_eq_abs,Matrix.mulVec,dotProduct]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg v))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul,← Real.norm_eq_abs (v j)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)

lemma test (h : ∀ v : J → ℝ, ‖A *ᵥ v‖ ≤ M * ‖v‖) (hm : 0 ≤ M) : rows A M := by
  intro i
  let v (j : J) : ℝ := if 0 ≤ A i j then 1 else -1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
    unfold v
    split <;> simp
  have he : ∑ j, |A i j| = (A *ᵥ v) i := by
    rw [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    unfold v
    split
    · rename_i hj; rw [abs_of_nonneg hj,mul_one]
    rename_i hj; rw [abs_of_neg (lt_of_not_ge hj),mul_neg_one]
  rw [he]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans ((h v).trans (mul_le_of_le_one_right hm hv))

end ChargeLimit.TraceBound
