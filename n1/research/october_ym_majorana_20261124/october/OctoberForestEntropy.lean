-- SPDX-License-Identifier: Apache-2.0
import YM.RG.History
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open scoped BigOperators

/-- The logarithm of the determinant of the paired spectrum is controlled by
    its arithmetic mean. The application takes `f i = (8+τ)^2 - a_i^2`. -/
theorem paired_spectrum_log_bound (n : ℕ) (f : Fin n → ℝ) {K : ℝ}
    (hK : 0 < K) (hf : ∀ i, 0 < f i) (htrace : ∑ i, f i ≤ n * K) :
    ∑ i, Real.log (f i) ≤ n * Real.log K := by
  have tangent (i : Fin n) : Real.log (f i) ≤ Real.log K + (f i / K - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i) hK)
    rw [Real.log_div (hf i).ne' hK.ne'] at h
    linarith
  have hmean : (∑ i, f i) / K ≤ n := (div_le_iff₀ hK).mpr htrace
  calc
    _ ≤ ∑ i, (Real.log K + (f i / K - 1)) := Finset.sum_le_sum (fun i _ => tangent i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      linarith

/-- At λ=9/4, u=19/40 the improved finite-volume rate is strictly negative. -/
theorem strict_forest_mass_witness :
    (171:ℝ)/80 - 3 * Real.log 2 - Real.log (8/7) / 2 < 0 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 8/7)
  norm_num only [inv_div] at h
  linarith [Real.log_two_gt_d9]

#print axioms paired_spectrum_log_bound
#print axioms strict_forest_mass_witness
end OctoberRecovery
