import SlopeSelection.Damp

/-! A lower order analytic correction controls exceptionally negative
real slopes. Its coefficient may deteriorate with the small power. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

def gain (p : ℝ) := Real.cos (Real.pi / 2 * (1 - p / 2))

variable {p : ℝ} {z u v : ℂ}

theorem gain_pos (hp : 0 < p) (hq : p ≤ 1 / 2) : 0 < gain p := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, mul_pos Real.pi_pos hp]

theorem slow_norm (hp : 0 < p) (h : 1 ≤ z.re) : ‖slow p z‖ ≤ ‖z‖ := by
  rw [slow, Complex.norm_cpow_real]
  exact Real.rpow_le_self_of_one_le (unit_le h) (by linarith)

theorem slow_re (hp : 0 < p) (hq : p ≤ 1 / 2) (h : 1 ≤ z.re) :
    gain p * ‖z‖ ^ (1 - p / 2) ≤ (slow p z).re := by
  rw [slow, Complex.cpow_def_of_ne_zero (nonzero h), Complex.exp_re, ← Complex.norm_exp,
    ← Complex.cpow_def_of_ne_zero (nonzero h), Complex.norm_cpow_real,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.log_im, mul_comm (gain p)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.cos_abs, gain]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · nlinarith [Real.pi_pos, mul_pos Real.pi_pos hp]
  · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - p / 2 by linarith)]
    exact mul_le_mul_of_nonneg_right (arg_bound h) (by linarith)

theorem slow_nonneg (hp : 0 < p) (hq : p ≤ 1 / 2) (h : 1 ≤ z.re) :
    0 ≤ (slow p z).re := by
  exact (mul_nonneg (gain_pos hp hq).le (by positivity)).trans (slow_re hp hq h)

theorem damp_size (hp : 0 < p) (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    ‖damp p u v‖ ≤ (max ‖u‖ ‖v‖) ^ (-p) := by
  rw [damp, norm_mul]
  rcases le_total ‖u‖ ‖v‖ with h|h
  · rw [max_eq_right h]
    refine (mul_le_of_le_one_left (norm_nonneg _) (tilt_norm hp a)).trans ?_
    rw [tilt, Complex.norm_cpow_real]
  · rw [max_eq_left h]
    refine (mul_le_of_le_one_right (norm_nonneg _) (tilt_norm hp b)).trans ?_
    rw [tilt, Complex.norm_cpow_real]

theorem penalty (hp : 0 < p) (hq : p ≤ 1 / 2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℝ, 1 ≤ m →
      2 * m ^ (1 - p) ≤ C + p * gain p * m ^ (1 - p / 2) := by
  have hg := mul_pos hp (gain_pos hp hq)
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (show 0 < p / 2 by linarith)).eventually
      (eventually_ge_atTop (2 / (p * gain p))))
  refine ⟨2 * max 1 M, by linarith [le_max_left (1 : ℝ) M], fun m hm => ?_⟩
  have he : 0 < m := by linarith
  rcases le_total m M with h|h
  · nlinarith [le_max_right (1 : ℝ) M, Real.rpow_le_self_of_one_le hm
      (show 1 - p ≤ 1 by linarith), mul_nonneg hg.le (Real.rpow_nonneg he.le (1 - p / 2))]
  · have hh : 2 ≤ m ^ (p / 2) * (p * gain p) := (div_le_iff₀ hg).mp (hM m h)
    rw [show 1 - p / 2 = 1 - p + p / 2 by ring, Real.rpow_add he]
    linarith [le_max_left (1 : ℝ) M,
      mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg he.le (1 - p))]

end SlopeSelection

#print axioms SlopeSelection.gain_pos
#print axioms SlopeSelection.slow_norm
#print axioms SlopeSelection.slow_re
#print axioms SlopeSelection.slow_nonneg
#print axioms SlopeSelection.damp_size
#print axioms SlopeSelection.penalty
