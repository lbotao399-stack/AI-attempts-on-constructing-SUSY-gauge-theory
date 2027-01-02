import MassPositive

/-! # A zero-free disk from a bound at one positive mass

The constant coefficient is kept separate. Each nonconstant monomial
at z gains at least one factor of ‖z‖ / m relative to its value at m.
This gives a lower bound on the real part throughout the disk.
-/
namespace Paper.Occupied
open Polynomial
variable (P : Polynomial ℝ) {m B : ℝ}

/-- The scaled tail bound does not divide by the comparison mass. -/
theorem mass_tail_bound (ha : ∀ j, 0 ≤ P.coeff j) (z : ℂ) (hz : ‖z‖ ≤ m) :
    m * ‖P.eval₂ (algebraMap ℝ ℂ) z - (Complex.ofReal (P.eval 0))‖ ≤
      ‖z‖ * (P.eval m - P.eval 0) := by
  have hm := (norm_nonneg z).trans hz
  rw [eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one,
    coeff_zero_eq_eval_zero, Complex.coe_algebraMap, add_sub_cancel_right,
    eval_eq_sum_range m, Finset.sum_range_succ', pow_zero, mul_one,
    coeff_zero_eq_eval_zero, add_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hm).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Complex.norm_of_nonneg (ha _), norm_pow, pow_succ, pow_succ]
  calc
    _ = (m * P.coeff (j+1) * ‖z‖) * ‖z‖^j := by ring
    _ ≤ (m * P.coeff (j+1) * ‖z‖) * m^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j)
        (mul_nonneg (mul_nonneg hm (ha _)) (norm_nonneg z))
    _ = _ := by ring

theorem mass_real_part_lower (ha : ∀ j, 0 ≤ P.coeff j)
    (hv : P.eval m ≤ B * P.eval 0) (z : ℂ) (hz : ‖z‖ ≤ m) :
    (m - (B-1)*‖z‖) * P.eval 0 ≤ m * (P.eval₂ (algebraMap ℝ ℂ) z).re := by
  have hr : P.eval 0 - (P.eval₂ (algebraMap ℝ ℂ) z).re ≤
      ‖P.eval₂ (algebraMap ℝ ℂ) z - (Complex.ofReal (P.eval 0))‖ := by
    rw [norm_sub_rev]
    exact Complex.re_le_norm ((Complex.ofReal (P.eval 0)) - P.eval₂ (algebraMap ℝ ℂ) z)
  have hm := (norm_nonneg z).trans hz
  have ht := (mul_le_mul_of_nonneg_left hr hm).trans
    ((mass_tail_bound P ha z hz).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub hv le_rfl) (norm_nonneg z)))
  linarith only [ht]

/-- The real part is strictly positive even on the boundary B * ‖z‖ = m. -/
theorem mass_real_part_pos (h0 : 0 < P.eval 0) (ha : ∀ j, 0 ≤ P.coeff j)
    (hm : 0 < m) (hv : P.eval m ≤ B * P.eval 0)
    (z : ℂ) (hz : B * ‖z‖ ≤ m) :
    0 < (P.eval₂ (algebraMap ℝ ℂ) z).re := by
  have hmin : P.eval 0 ≤ P.eval m := by
    rw [eval_eq_sum_range m, Finset.sum_range_succ', pow_zero, mul_one,
      coeff_zero_eq_eval_zero]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
      mul_nonneg (ha _) (pow_nonneg hm.le _))
  have hb : 1 ≤ B := (mul_le_mul_iff_left₀ h0).mp (by rw [one_mul]; exact hmin.trans hv)
  have hr : ‖z‖ ≤ m := (le_mul_of_one_le_left (norm_nonneg z) hb).trans hz
  have hp : 0 < m - (B-1)*‖z‖ := by
    rcases (norm_nonneg z).eq_or_lt with e | p
    · rw [← e,mul_zero,sub_zero]
      exact hm
    linarith only [hz,p]
  exact pos_of_mul_pos_right ((mul_pos hp h0).trans_le (mass_real_part_lower P ha hv z hr)) hm.le

theorem mass_zero_free_closed (h0 : 0 < P.eval 0) (ha : ∀ j, 0 ≤ P.coeff j)
    (hm : 0 < m) (hv : P.eval m ≤ B * P.eval 0) :
    ∀ z : ℂ, B * ‖z‖ ≤ m → P.eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  intro z hz he
  have hp := mass_real_part_pos P h0 ha hm hv z hz
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem mass_zero_free (h0 : 0 < P.eval 0) (ha : ∀ j, 0 ≤ P.coeff j)
    (hm : 0 < m) (hv : P.eval m ≤ B * P.eval 0) :
    ∀ z : ℂ, B * ‖z‖ < m → P.eval₂ (algebraMap ℝ ℂ) z ≠ 0 :=
  fun z hz => mass_zero_free_closed P h0 ha hm hv z hz.le

end Paper.Occupied
