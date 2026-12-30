import Mathlib

/-! Vacuum energy (7c)–(7d). Choose a finite comparison level
after the required accuracy, then let the microscopic depth increase.
There is no diagonal estimate at a moving level in this argument. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

theorem fixed_level_zero {d : ℕ → ℕ → ℝ}
    (pos : ∀ s N, 0 ≤ d s N)
    (pass : ∀ s, ∀ ε > 0, ∀ᶠ N in atTop, d s N ≤ d (s+1) N + ε)
    (fine : ∀ ε > 0, ∀ᶠ m in atTop, ∀ᶠ N in atTop, d m N ≤ ε)
    (s : ℕ) : Tendsto (d s) atTop (𝓝 0) := by
  have transfer (m : ℕ) (h : s ≤ m) : ∀ ε > 0, ∀ᶠ N in atTop, d s N ≤ d m N + ε := by
    induction m, h using Nat.le_induction with
    | base =>
      intro ε he
      exact Eventually.of_forall fun _ => le_add_of_nonneg_right he.le
    | succ m _ ih =>
      intro ε he
      filter_upwards [ih _ (half_pos he),pass m _ (half_pos he)] with N a b
      linarith only [a,b]
  rw [Metric.tendsto_nhds]
  intro ε he
  have ht : 0 < ε/3 := by positivity
  obtain ⟨m,hsm,hm⟩ := ((eventually_ge_atTop s).and (fine _ ht)).exists
  filter_upwards [transfer m hsm _ ht,hm] with N hn h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (pos _ _)]
  linarith only [hn,h,he]

theorem weighted_step {D : ℝ} (hD : 0 ≤ D) {s : ℕ} {v w r : ℝ} (hw : 0 ≤ w)
    (h : v ≤ Real.exp (D*((s:ℝ)+1)) * w + r) :
    Real.exp (D*(s:ℝ)^2)*v ≤ Real.exp (D*((s+1:ℕ):ℝ)^2)*w + Real.exp (D*(s:ℝ)^2)*r := by
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [mul_add,← mul_assoc,← Real.exp_add]
  refine add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hw) le_rfl
  push_cast
  linarith only [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) s)]

#print axioms XuGap.SelectedSector.fixed_level_zero
#print axioms XuGap.SelectedSector.weighted_step
end XuGap.SelectedSector
