import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Average errors on moving intervals of scales

The initial and final scale may both move with the cutoff. A single
bound on each step tending to zero gives a sublinear cumulative error
uniformly in the starting scale. -/

namespace Paper
open Finset Filter
open scoped Topology
noncomputable section

/-- A fixed initial cost and an arbitrarily small cost per step.
Every early scale is charged at most once, whatever the starting index. -/
theorem window_error {e : ℕ → ℝ} (z : Tendsto e atTop (𝓝 0)) (C : ℝ)
    {ε : ℝ} (p : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ,
      C + ∑ i ∈ range n, e (j+i) ≤ ε * (n:ℝ) := by
  obtain ⟨k,a⟩ := eventually_atTop.mp (z.eventually (gt_mem_nhds (half_pos p)))
  let f := fun i => if i < k then |e i| else 0
  let D := C + ∑ i ∈ range k, |e i|
  obtain ⟨n₀,u⟩ := eventually_atTop.mp ((tendsto_const_div_atTop_nhds_zero_nat D).eventually
    (gt_mem_nhds (by positivity : 0 < ε/2)))
  refine ⟨max n₀ 1,fun n hn j => ?_⟩
  obtain ⟨b,h⟩ := max_le_iff.mp hn
  have t : (0:ℝ) < n := by exact_mod_cast h
  have g : D ≤ ε/2 * n := ((div_lt_iff₀ t).mp (u n b)).le
  have s : ∑ i ∈ range n, f (j+i) ≤ ∑ i ∈ range k, |e i| := by
    let S := (range n).image (fun i => j+i)
    have z : ∑ i ∈ S, f i = ∑ i ∈ range n, f (j+i) :=
      sum_image (fun _ _ _ _ r => Nat.add_left_cancel r)
    rw [← z]
    unfold f
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    exact fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have c : ∑ i ∈ range n, e (j+i) ≤ ∑ i ∈ range n, (f (j+i) + ε/2) := by
    refine sum_le_sum fun i _ => ?_
    unfold f
    split
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (half_pos p).le)
    next v => rw [zero_add]; exact (show e (j+i) < ε/2 from a _ (le_of_not_gt v)).le
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at c
  unfold D at g
  linarith only [c,g,s]

/-- The initial scale can move with n. No uniform rate of decay of
the individual errors is required beyond the stated convergence. -/
theorem window_slope {e : ℕ → ℝ} (z : Tendsto e atTop (𝓝 0))
    {C A : ℝ} {j : ℕ → ℕ} {v : ℕ → ℝ}
    (b : ∀ n, |v n - (n:ℝ)*A| ≤ C + ∑ i ∈ range n, e (j n+i)) :
    Tendsto (fun n => v n / (n:ℝ)) atTop (𝓝 A) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨n₀,h⟩ := window_error z C (half_pos p)
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0] with n hn t
  have g : (0 : ℝ) < n := Nat.cast_pos.mpr t
  rw [Real.dist_eq,div_sub' g.ne',abs_div,abs_of_pos g]
  exact lt_of_le_of_lt ((div_le_iff₀ g).mpr ((b n).trans (h n hn (j n)))) (half_lt_self p)

/-- The factor by which the bare coupling multiplies a given linear
schedule tends to the quotient of the two slopes. -/
theorem slope_quotient {u v : ℕ → ℝ} {a b : ℝ} (p : b ≠ 0)
    (y : Tendsto (fun k => u k / (k:ℝ)) atTop (𝓝 a))
    (z : Tendsto (fun k => v k / (k:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun k => u k / v k) atTop (𝓝 (a / b)) := by
  refine (y.div z p).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_div_div_cancel_right₀ (show 0 < (n:ℝ) from Nat.cast_pos.mpr hn).ne' _ _

theorem affine_slope {u : ℕ → ℝ} {a : ℝ}
    (y : Tendsto (fun k => u k / (k:ℝ)) atTop (𝓝 a)) (b c : ℝ) :
    Tendsto (fun k => (b*u k + c) / (k:ℝ)) atTop (𝓝 (b*a)) := by
  have z := (y.const_mul b).add (tendsto_const_div_atTop_nhds_zero_nat c)
  simp only [add_zero,← mul_div_assoc,← add_div] at z
  exact z

theorem slope_growth {u : ℕ → ℝ} {a : ℝ} (p : 0 < a)
    (y : Tendsto (fun k => u k / (k:ℝ)) atTop (𝓝 a)) :
    Tendsto u atTop atTop ∧ ∀ᶠ k : ℕ in atTop, u k ≤ (a+1)*k := by
  constructor
  · refine (y.pos_mul_atTop p tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (show 0 < (n:ℝ) from Nat.cast_pos.mpr hn).ne'
  filter_upwards [eventually_gt_atTop 0,y.eventually (ge_mem_nhds (by linarith : a < a+1))] with n hn h
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp h

theorem expected_slope (x d : ℝ) :
    Tendsto (fun k : ℕ => (x+k*d) / (k:ℝ)) atTop (𝓝 d) := by
  have p := (tendsto_const_div_atTop_nhds_zero_nat x).add_const d
  rw [zero_add] at p
  apply p.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [add_div,mul_div_cancel_left₀ _ (show 0 < (k:ℝ) from Nat.cast_pos.mpr hk).ne']

end
end Paper
