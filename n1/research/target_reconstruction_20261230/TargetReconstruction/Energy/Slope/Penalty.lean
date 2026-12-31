import TargetReconstruction.Energy.Slope.Slow

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Penalty.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The exceptional-slope cost is paid once, independently of the size
of the two Herglotz lifts. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

def flow (u v : ℂ) := -Complex.I * (u - v)

def barrier (p : ℝ) (u v : ℂ) : ℂ :=
  1 - damp p u v + flow u v * damp p u v + 4 * p * (u + v) +
    p * (slow p u + slow p v)

variable {p : ℝ} {u v : ℂ}

theorem flow_im (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    |(flow u v).im| ≤ u.re + v.re := by
  simp only [flow, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
  rw [abs_le]
  constructor <;> linarith

theorem flow_norm (u v : ℂ) : ‖flow u v‖ ≤ ‖u‖ + ‖v‖ := by
  rw [flow, norm_mul, norm_neg, Complex.norm_I, one_mul]
  exact norm_sub_le _ _

theorem mild (hp : 0 < p) (hq : p ≤ 1/2) (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    1 - (damp p u v).re + (flow u v).re * (damp p u v).re ≤
    (barrier p u v).re := by
  have t := (le_abs_self _).trans (show |(flow u v).im * (damp p u v).im| ≤
      (u.re + v.re) * (4*p) by
    rw [abs_mul]
    exact mul_le_mul (flow_im a b) (damp_im hp a b) (abs_nonneg _) (by linarith))
  simp only [barrier, Complex.add_re, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
  linarith [mul_nonneg hp.le (add_nonneg (slow_nonneg hp hq a) (slow_nonneg hp hq b))]

theorem large (hp : 0 < p) (hq : p ≤ 1/2) {C : ℝ}
    (hC : ∀ m : ℝ, 1 ≤ m → 2 * m ^ (1 - p) ≤ C + p * gain p * m ^ (1 - p / 2))
    (a : 1 ≤ u.re) (b : 1 ≤ v.re) : -C ≤ (barrier p u v).re := by
  let m := max ‖u‖ ‖v‖
  have hm : 1 ≤ m := le_max_of_le_left (unit_le a)
  have h₁ : ‖flow u v * damp p u v‖ ≤ 2 * m ^ (1 - p) := by
    rw [norm_mul, Real.rpow_sub (show 0 < m by linarith), Real.rpow_one, ← mul_div_assoc,
      div_eq_mul_inv, ← Real.rpow_neg (by linarith : 0 ≤ m)]
    exact mul_le_mul ((flow_norm u v).trans (by
      change ‖u‖ + ‖v‖ ≤ 2 * max ‖u‖ ‖v‖
      linarith [le_max_left ‖u‖ ‖v‖, le_max_right ‖u‖ ‖v‖])) (damp_size hp a b)
      (norm_nonneg _) (by linarith)
  have h₂ : gain p * m ^ (1 - p/2) ≤ (slow p u).re + (slow p v).re := by
    dsimp [m]
    rcases le_total ‖u‖ ‖v‖ with h|h
    · rw [max_eq_right h]
      linarith [slow_re hp hq b, slow_nonneg hp hq a]
    · rw [max_eq_left h]
      linarith [slow_re hp hq a, slow_nonneg hp hq b]
  have h₃ := (Complex.abs_re_le_norm _).trans h₁
  have h₄ := (Complex.re_le_norm _).trans (damp_norm hp a b)
  have e : (barrier p u v).re = 1 - (damp p u v).re +
      (flow u v * damp p u v).re + 4*p*(u.re + v.re) +
      p*((slow p u).re + (slow p v).re) := by
    rw [barrier, Complex.add_re, Complex.add_re, Complex.add_re, Complex.sub_re,
      Complex.one_re, Complex.mul_re (4 * _), Complex.mul_re (p : ℂ)]
    simp
  rw [e]
  linarith [(abs_le.mp h₃).1, hC m hm, mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_nonneg hp.le (show 0 ≤ u.re + v.re by linarith)]

end SlopeSelection
