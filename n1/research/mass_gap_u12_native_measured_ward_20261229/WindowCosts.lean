import XuGap.WindowGrouped
import XuGap.WindowGrowth

/-!
# Costs at fixed degree as the fine cutoff is removed

The envelope of the intact uncut sublists is only assumed bounded
in integral. The expensive price is always paired with the rapid
difference.
-/

noncomputable section
open Filter Topology
namespace XuGap.Measured.Window

variable {θ : ℝ} {M K δ W : ℕ → ℝ}

theorem price_control (hθ : 0 < θ) (hm : Controlled θ M) (d : ℕ) :
    Controlled θ (fun n => price (M n) d) := by
  induction d with
  | zero => simpa only [price] using controlled_const hθ 1
  | succ d ih =>
    exact (controlled_const hθ (d+1 : ℝ)).mul
      ((hm.add (controlled_const hθ 1) hθ).mul ih)

theorem expense_control (hθ : 0 < θ) (hm : Controlled θ M)
    (hk : Controlled θ K) (d : ℕ) :
    Controlled θ (fun n => expense d (M n) (K n)) :=
  (controlled_const hθ ((2 : ℝ)^d)).mul ((price_control hθ hm d).mul hk)

theorem crude_control (hθ : 0 < θ) (hm : Controlled θ M)
    (hk : Controlled θ K) (d : ℕ) :
    Controlled θ (fun n => crude d (M n) (K n)) :=
  ((expense_control hθ hm hk d).mul hm).add hk hθ

theorem marked_control (hθ : 0 < θ) (hm : Controlled θ M) (hk : Controlled θ K)
    (hd : Controlled θ δ) (r d : ℕ) :
    Controlled θ (fun n => markedExpense r d (M n) (K n) (δ n)) :=
  (((controlled_const hθ (r:ℝ)).mul (hm.pow hθ (r-1))).mul
    (crude_control hθ hm hk d)).add ((hd.pow hθ r).mul (expense_control hθ hm hk d)) hθ

theorem controlled_bounded {C : ℝ} (hθ : 0 < θ) (h : ∀ᶠ n in atTop, |W n| ≤ C) :
    Controlled θ W :=
  (controlled_const hθ C).mono (h.mono fun _ hn => hn.trans (le_abs_self _))

theorem small_limit (hd : Tendsto δ atTop (𝓝 0)) (d : ℕ) :
    Tendsto (fun n => small d (δ n)) atTop (𝓝 0) := by
  simpa only [small, mul_zero] using (hd.const_mul (price 1 d)).const_mul ((2 : ℝ)^d)

theorem marked_small_limit (hd : Tendsto δ atTop (𝓝 0)) {r : ℕ} (hr : 0 < r) (d : ℕ) :
    Tendsto (fun n => markedSmall r d (δ n)) atTop (𝓝 0) := by
  simpa only [markedSmall, zero_pow hr.ne', zero_mul] using
    (hd.pow r).mul ((small_limit hd d).add_const 1)

theorem bounded_times_small {C : ℝ} (hw : ∀ᶠ n in atTop, |W n| ≤ C)
    (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => δ n * W n) atTop (𝓝 0) := by
  have h := hd.abs.mul_const C
  rw [abs_zero, zero_mul] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hw] with n hn
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem total_cost_limit {C : ℝ} {e q : ℕ → ℝ} (hk : Controlled θ K) (he : Rapid θ e)
    (hq : Tendsto q atTop (𝓝 0)) (hw : ∀ᶠ n in atTop, |W n| ≤ C) :
    Tendsto (fun n => K n * e n + q n * W n) atTop (𝓝 0) := by
  simpa only [add_zero] using (hk.rapid_mul he).limit.add (bounded_times_small hw hq)

#print axioms XuGap.Measured.Window.price_control
#print axioms XuGap.Measured.Window.expense_control
#print axioms XuGap.Measured.Window.crude_control
#print axioms XuGap.Measured.Window.marked_control
#print axioms XuGap.Measured.Window.controlled_bounded
#print axioms XuGap.Measured.Window.small_limit
#print axioms XuGap.Measured.Window.marked_small_limit
#print axioms XuGap.Measured.Window.bounded_times_small
#print axioms XuGap.Measured.Window.total_cost_limit

end XuGap.Measured.Window
