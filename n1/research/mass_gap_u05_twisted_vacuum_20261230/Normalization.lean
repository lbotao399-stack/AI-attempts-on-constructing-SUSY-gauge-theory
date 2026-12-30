import Mathlib

/-! Transfer between two exponential normalizations without choosing limits of their scalar corrections. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped BigOperators

theorem small_product {f g : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ N in atTop, |f N| ≤ C) (ht : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun N => f N * g N) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at ht ⊢
  have hl := ht.const_mul C
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hl
  filter_upwards [h] with N hN
  simp only [Function.comp_apply,abs_mul]
  exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)

theorem normalize_limit {x y d e : ℕ → ℝ} {C T : ℝ}
    (hx : ∀ᶠ N in atTop, x N ≤ C) (he : ∀ᶠ N in atTop, |e N| ≤ T)
    (hxy : Tendsto (fun N => x N - y N) atTop (𝓝 0))
    (hde : Tendsto (fun N => d N - e N) atTop (𝓝 0)) :
    Tendsto (fun N => Real.exp (x N) * d N - Real.exp (y N) * e N) atTop (𝓝 0) := by
  have hw : Tendsto (fun N => 1 - Real.exp (-(x N - y N))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hxy.neg.rexp
  have hsum := hde.add (small_product he hw)
  rw [zero_add] at hsum
  have hbound : ∀ᶠ N in atTop, |Real.exp (x N)| ≤ Real.exp C := by
    filter_upwards [hx] with N hN
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact hN
  refine (small_product hbound hsum).congr' ?_
  filter_upwards with N
  have h : Real.exp (x N) * Real.exp (-(x N - y N)) = Real.exp (y N) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination -(e N) * h

#print axioms TwistedVacuum.small_product
#print axioms TwistedVacuum.normalize_limit

end TwistedVacuum
end
