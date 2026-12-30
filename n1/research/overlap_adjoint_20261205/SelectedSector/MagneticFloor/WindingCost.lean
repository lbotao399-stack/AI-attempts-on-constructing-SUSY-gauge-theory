import Mathlib

/-! Vacuum energy §2, (7b)–(7d). The winding error dominates
even a product of exponentially growing one-step costs. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

theorem winding_price {b c : ℝ} (hb : 1 < b) (hc : 0 < c) (D : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      Real.exp (D*(m:ℝ)^2) * Real.exp (-(c*b^m)) ≤ Real.exp (-1:ℝ)^m := by
  have h : Tendsto (fun m : ℕ => D*((m:ℝ)^2 / b^m) + (m:ℝ)/b^m) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 hb).const_mul D).add
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hb)
  filter_upwards [h.eventually (ge_mem_nhds hc)] with m hm
  change D*((m:ℝ)^2/b^m) + (m:ℝ)/b^m ≤ c at hm
  rw [← mul_div_assoc,← add_div,div_le_iff₀ (pow_pos (zero_lt_one.trans hb) m)] at hm
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [hm]

theorem winding_summable {b c : ℝ} (hb : 1 < b) (hc : 0 < c) (D W : ℝ) :
    Summable (fun m : ℕ => Real.exp (D*(m:ℝ)^2) * (W * Real.exp (-(c*b^m)))) := by
  have h : Summable (fun m : ℕ => Real.exp (D*(m:ℝ)^2) * Real.exp (-(c*b^m))) := by
    refine Summable.of_norm_bounded_eventually_nat (fun n : ℕ => Real.exp (-1:ℝ)^n)
      (summable_geometric_of_lt_one (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))) ?_
    filter_upwards [winding_price hb hc D] with m hm
    rw [Real.norm_of_nonneg (by positivity)]
    exact hm
  simpa only [mul_left_comm W] using h.mul_left W

theorem winding_volume {b c : ℝ} (hb : 1 < b) (hc : 0 < c) (L V W : ℝ) (hL : 1 ≤ L) :
    Summable (fun m : ℕ => (V * L^m)^4 * (W * Real.exp (-(c*b^m)))) := by
  have hp := zero_lt_one.trans_le hL
  have h : Summable (fun m : ℕ => (L^m)^4 * Real.exp (-(c*b^m))) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      (winding_summable hb hc (4 * Real.log L) 1)
    intro m
    rw [one_mul,← Real.exp_log (show 0 < (L^m)^4 by positivity),Real.log_pow,Real.log_pow]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    have h : (m:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right h (Real.log_nonneg hL)]
  convert (h.mul_left W).mul_left (V^4) using 1
  ext m
  rw [mul_pow]
  ring

#print axioms XuGap.SelectedSector.winding_price
#print axioms XuGap.SelectedSector.winding_summable
#print axioms XuGap.SelectedSector.winding_volume
end XuGap.SelectedSector
