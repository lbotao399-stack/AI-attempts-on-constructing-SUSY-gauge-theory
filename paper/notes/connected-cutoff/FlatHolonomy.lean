import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two flat spectra in the accompanying calculation. Only the scalar
inequality for the spectra is asserted here. -/
namespace Paper.Reflection
open Real Set

private lemma heat_ratio_anti :
    StrictAntiOn (fun x : ℝ => sinh x / (x * cosh x)) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) :=
    (Real.hasDerivAt_sinh x).div ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x))
      (mul_pos hx (Real.cosh_pos x)).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  have hp : 0 < x := interior_subset hx
  change deriv (sinh / ((fun t : ℝ => t) * cosh)) x < 0
  rw [(hd x hp).deriv]
  simp only [Pi.mul_apply]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h := Real.self_lt_sinh_iff.mpr (show 0 < 2*x by positivity)
  rw [Real.sinh_two_mul] at h
  nlinarith only [h, congrArg (fun z : ℝ => x*z) (Real.cosh_sq_sub_sinh_sq x)]

private lemma heat_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ x ∈ Ioo a b, log (cosh b) - log (cosh a) =
      ((b^2-a^2)/2) * (sinh x / (x * cosh x)) := by
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => log (cosh t)) (fun t => sinh t / cosh t) hab
    ((Real.continuous_cosh.log fun t => (Real.cosh_pos t).ne').continuousOn)
    (fun t _ => (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne')
    (fun t => t^2) (fun t => 2*t) (continuous_id.pow 2).continuousOn
    (fun t _ => by simpa [Pi.pow_def] using (hasDerivAt_id' t).pow 2)
  have hp := ha.trans hx.1
  refine ⟨x, hx, ?_⟩
  have hc := Real.cosh_pos x
  field_simp at he ⊢
  linarith only [he]

/-- Positive heat time distinguishes the two flat spectra with squared
Wilson eigenvalues 13 and (7,13,19), including the Majorana half power. -/
theorem flat_holonomy_weight_lt {u : ℝ} (hu : 0 < u) :
    32 * (log (cosh (u*√7/2)) + log (cosh (u*√13/2)) + log (cosh (u*√19/2))) <
      96 * log (cosh (u*√13/2)) := by
  have hab : u*√7/2 < u*√13/2 := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hu) (by norm_num)
  have hbc : u*√13/2 < u*√19/2 := by
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hu) (by norm_num)
  obtain ⟨x, hx, h1⟩ := heat_ratio (by positivity) hab
  obtain ⟨y, hy, h2⟩ := heat_ratio (by positivity) hbc
  have xp : 0 < x := lt_trans (by positivity) hx.1
  have yp : 0 < y := lt_trans (by positivity) hy.1
  have h3 := heat_ratio_anti xp yp (hx.2.trans hy.1)
  have e : (u*√19/2)^2 - (u*√13/2)^2 = (u*√13/2)^2 - (u*√7/2)^2 := by
    simp only [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 19),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
    ring
  rw [e] at h2
  have hh := mul_lt_mul_of_pos_left h3 (half_pos
    (sub_pos.mpr (sq_lt_sq' (by linarith [show 0 < u*√7/2 by positivity]) hab)))
  dsimp at hh
  linarith only [hh, h1, h2]

end Paper.Reflection
