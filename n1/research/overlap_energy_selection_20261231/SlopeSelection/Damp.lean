import Recon.Proof.MomentIntegral

/-! Analytic damping on two translated right half-planes.
Small powers control the argument independently of the size. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

def clip (x : ℝ) : ℝ := min 1 (max x 0)

def tilt (p : ℝ) (z : ℂ) := z ^ ((-p : ℝ) : ℂ)
def slow (p : ℝ) (z : ℂ) := z ^ ((1 - p / 2 : ℝ) : ℂ)
def damp (p : ℝ) (u v : ℂ) := tilt p u * tilt p v

variable {p : ℝ} {z u v : ℂ}

theorem unit_le (h : 1 ≤ z.re) : 1 ≤ ‖z‖ :=
  h.trans (Complex.re_le_norm _)

theorem arg_bound (h : 1 ≤ z.re) : |z.arg| ≤ Real.pi / 2 :=
  Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith)

theorem nonzero (h : 1 ≤ z.re) : z ≠ 0 := by
  intro ez
  norm_num [ez] at h

theorem log_bound (h : 1 ≤ z.re) : ‖Complex.log z‖ ≤ 3 * ‖z‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (unit_le h))]
  linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (unit_le h)), arg_bound h,
    Real.pi_lt_four, unit_le h]

theorem tilt_norm (hp : 0 < p) (h : 1 ≤ z.re) : ‖tilt p z‖ ≤ 1 := by
  rw [tilt, Complex.norm_cpow_real]
  exact Real.rpow_le_one_of_one_le_of_nonpos (unit_le h) (neg_nonpos.mpr hp.le)

theorem tilt_im (hp : 0 < p) (h : 1 ≤ z.re) : |(tilt p z).im| ≤ 2 * p := by
  have he : ‖tilt p z‖ ≤ 1 := tilt_norm hp h
  rw [tilt, Complex.cpow_def_of_ne_zero (nonzero h), Complex.norm_exp] at he
  rw [tilt, Complex.cpow_def_of_ne_zero (nonzero h), Complex.exp_im, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans (Real.abs_sin_le_abs.trans ?_)
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    Complex.log_im, abs_mul, abs_neg, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (by linarith [arg_bound h, Real.pi_lt_four]) hp.le

theorem tilt_one (hp : 0 < p) (h : 1 ≤ z.re) : ‖tilt p z - 1‖ ≤ 6 * p * ‖z‖ := by
  have a : ‖Complex.log z * ((-p : ℝ) : ℂ)‖ ≤ 3 * ‖z‖ * p := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (log_bound h) hp.le
  by_cases b : ‖Complex.log z * ((-p : ℝ) : ℂ)‖ ≤ 1
  · rw [tilt, Complex.cpow_def_of_ne_zero (nonzero h)]
    exact (Complex.norm_exp_sub_one_le b).trans (by nlinarith)
  · have k := norm_sub_le (tilt p z) 1
    rw [norm_one] at k
    nlinarith [tilt_norm hp h]

theorem half_angle (hp : 0 < p) (hp' : p ≤ 1 / 2) (h : 1 ≤ z.re) :
    |(Complex.log z * ((-p : ℝ) : ℂ)).im| ≤ Real.pi / 4 := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.log_im, abs_mul, abs_neg, abs_of_pos hp]
  nlinarith [mul_le_mul (arg_bound h) hp' hp.le (by positivity)]

theorem damp_re (hp : 0 < p) (hp' : p ≤ 1 / 2) (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    0 ≤ (damp p u v).re := by
  rw [damp, tilt, tilt, Complex.cpow_def_of_ne_zero (nonzero a),
    Complex.cpow_def_of_ne_zero (nonzero b), ← Complex.exp_add, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  rw [Complex.add_im]
  obtain ⟨l, r⟩ := abs_le.mp (half_angle hp hp' a)
  obtain ⟨s, t⟩ := abs_le.mp (half_angle hp hp' b)
  constructor <;> linarith

theorem damp_norm (hp : 0 < p) (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    ‖damp p u v‖ ≤ 1 := by
  rw [damp, norm_mul]
  exact mul_le_one₀ (tilt_norm hp a) (norm_nonneg _) (tilt_norm hp b)

theorem damp_im (hp : 0 < p) (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    |(damp p u v).im| ≤ 4 * p := by
  rw [damp, Complex.mul_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_of_le_one_left (abs_nonneg (tilt p v).im)
    ((Complex.abs_re_le_norm _).trans (tilt_norm hp a))
  have h₂ := mul_le_of_le_one_right (abs_nonneg (tilt p u).im)
    ((Complex.abs_re_le_norm _).trans (tilt_norm hp b))
  linarith [tilt_im hp a, tilt_im hp b]

theorem damp_one (hp : 0 < p) (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    ‖damp p u v - 1‖ ≤ 6 * p * (‖u‖ + ‖v‖) := by
  rw [damp, show tilt p u * tilt p v - 1 = (tilt p u - 1) * tilt p v + (tilt p v - 1) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, mul_add]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (tilt_norm hp b)).trans
    (tilt_one hp a)) (tilt_one hp b)

end SlopeSelection

#print axioms SlopeSelection.unit_le
#print axioms SlopeSelection.arg_bound
#print axioms SlopeSelection.nonzero
#print axioms SlopeSelection.log_bound
#print axioms SlopeSelection.tilt_norm
#print axioms SlopeSelection.tilt_im
#print axioms SlopeSelection.tilt_one
#print axioms SlopeSelection.half_angle
#print axioms SlopeSelection.damp_re
#print axioms SlopeSelection.damp_norm
#print axioms SlopeSelection.damp_im
#print axioms SlopeSelection.damp_one
