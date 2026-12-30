import XuGap.TransportSeparate

/-! Keep both off-diagonal evaluations inside the same two-mass disk. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)
variable {J : ℕ} {A B : ℂ} {D E : ℝ}

theorem priced_row {u a x C : ℝ} (hu : 0 ≤ u) (h₁ : u ≤ 1) (ha : |a| ≤ C)
    (hx : u*x^2 ≤ 1) : u * (a * (x^2-1)) ≤ C := by
  have hd : |u*x^2-u| ≤ 1 := abs_le.mpr
    ⟨by linarith only [mul_nonneg hu (sq_nonneg x),h₁], by linarith only [hx,hu]⟩
  rw [show u * (a * (x^2-1)) = a * (u*x^2-u) by ring]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg a) hd).trans ha)

theorem priced_quadratic {u a b t C : ℝ} (hu : 0 ≤ u) (h₁ : u ≤ 1)
    (ha : |a| ≤ C) (hb : |b| ≤ C)
    (hx : u * Real.exp t ^ 2 ≤ 1) (hy : u * Real.exp (-t) ^ 2 ≤ 1) :
    u * quadratic a b t ≤ 2*C := by
  rw [quadratic, mul_add, two_mul]
  exact add_le_add (priced_row hu h₁ ha hx) (priced_row hu h₁ hb hy)

theorem move_to_edge {M : ℝ} (hm : 0 < m) (h : m ≤ M) :
    0 ≤ Real.log (M/m) ∧ (m/M)^2 ≤ 1 ∧
    (m/M)^2 * Real.exp (Real.log (M/m)) ^ 2 ≤ 1 ∧
    (m/M)^2 * Real.exp (-Real.log (M/m)) ^ 2 ≤ 1 := by
  have hM : 0 < M := hm.trans_le h
  have ht : 0 ≤ Real.log (M/m) :=
    Real.log_nonneg ((one_le_div hm).mpr h)
  have h₁ : (m/M)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hM).mpr h)
  refine ⟨ht, h₁, ?_, ?_⟩
  · rw [Real.exp_log (by positivity), ← mul_pow, div_mul_div_cancel₀ hM.ne',
        div_self hm.ne', one_pow]
  · exact mul_le_one₀ h₁ (by positivity)
      (pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)))

theorem response_pair {u t C : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (h₁ : u ≤ 1)
    (ha : |A.re| ≤ C) (hb : |B.re| ≤ C)
    (hx : u * Real.exp t ^ 2 ≤ 1) (hy : u * Real.exp (-t) ^ 2 ≤ 1)
    (hp : residual r m A B u E t) (hn : residual r m A B u E ((-t:ℝ):ℂ)) :
    response r m t + response r m (-t) ≤ 2*Real.exp (2*C + E) := by
  rw [two_mul]
  exact add_le_add
    ((restore_real r m hm hp).trans
      (Real.exp_le_exp.mpr (add_le_add_right (priced_quadratic hu h₁ ha hb hx hy) _)))
    ((restore_real r m hm hn).trans
      (Real.exp_le_exp.mpr (add_le_add_right
        (priced_quadratic hu h₁ ha hb hy (by simpa only [neg_neg] using hx)) _)))

#print axioms XuGap.LocalIndex.priced_row
#print axioms XuGap.LocalIndex.priced_quadratic
#print axioms XuGap.LocalIndex.move_to_edge
#print axioms XuGap.LocalIndex.response_pair

end XuGap.LocalIndex
end
