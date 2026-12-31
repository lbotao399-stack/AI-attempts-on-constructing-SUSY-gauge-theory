import SlopeSelection.Penalty

/-! The cost of a large negative derivative is clipped. The integrated
error will instead be estimated on three sides of a rectangle. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min zero_le_one (le_max_right _ _)

theorem clip_le_one (x : ℝ) : clip x ≤ 1 := min_le_left _ _

theorem clip_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  rw [clip, max_eq_right h, min_eq_right zero_le_one]

theorem clip_cont : Continuous clip := by unfold clip; fun_prop

theorem clipped {p : ℝ} (hp : 0 < p) (hq : p ≤ 1/2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u v : ℂ, 1 ≤ u.re → 1 ≤ v.re →
    clip (flow u v).re ≤ (barrier p u v).re + C * clip (-(flow u v).re) := by
  obtain ⟨C, hc, h⟩ := penalty hp hq
  refine ⟨C, hc, fun u v a b => ?_⟩
  have m := mild hp hq a b
  have w₀ := damp_re hp hq a b
  have w₁ := (Complex.re_le_norm _).trans (damp_norm hp a b)
  rcases le_total 0 (flow u v).re with l|l
  · rw [clip_zero (neg_nonpos.mpr l), mul_zero, add_zero, clip, max_eq_left l]
    rcases le_total 1 (flow u v).re with t|t
    · rw [min_eq_left t]
      nlinarith
    · rw [min_eq_right t]
      nlinarith
  · rw [clip_zero l, clip, max_eq_left (neg_nonneg.mpr l)]
    rcases le_total 1 (-(flow u v).re) with t|t
    · rw [min_eq_left t, mul_one]
      linarith [large hp hq h a b]
    · rw [min_eq_right t]
      nlinarith

def excess (p : ℝ) (u v : ℂ) := barrier p u v - flow u v

theorem excess_bound {p : ℝ} (hp : 0 < p) {u v : ℂ} (a : 1 ≤ u.re) (b : 1 ≤ v.re) :
    ‖excess p u v‖ ≤ 20 * p * (‖u‖ + ‖v‖)^2 := by
  let d := ‖u‖ + ‖v‖
  have hd : 1 ≤ d := by dsimp [d]; linarith [unit_le a, unit_le b]
  rw [excess, barrier, show 1 - damp p u v + flow u v * damp p u v + 4*p*(u+v) +
          p*(slow p u + slow p v) - flow u v =
        (flow u v - 1)*(damp p u v - 1) + 4*p*(u+v) + p*(slow p u + slow p v) by ring]
  refine (norm_add_le _ _).trans ((add_le_add
    (b := 12*p*d^2 + 4*p*d) (d := p*d) ?_ ?_).trans ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, show 12 * p * d^2 = 2 * d * (6*p*d) by ring]
      apply mul_le_mul _ (damp_one hp a b) (norm_nonneg _) (by linarith)
      have h := norm_sub_le (flow u v) 1
      rw [norm_one] at h
      linarith [show ‖flow u v‖ ≤ d from flow_norm u v]
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (slow_norm hp a) (slow_norm hp b))) hp.le
  · change _ ≤ 20 * p * d ^ 2
    have e : d ≤ d^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e hp.le, mul_nonneg hp.le (sq_nonneg d)]

end SlopeSelection

#print axioms SlopeSelection.clip_nonneg
#print axioms SlopeSelection.clip_le_one
#print axioms SlopeSelection.clip_zero
#print axioms SlopeSelection.clip_cont
#print axioms SlopeSelection.clipped
#print axioms SlopeSelection.excess_bound
