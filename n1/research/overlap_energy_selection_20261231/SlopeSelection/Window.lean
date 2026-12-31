import SlopeSelection.Pair

/-! Choose one endpoint for a whole history. Older boxes use the
same real argument and their own one-step images of it. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open Metric Recon.Moment
open Complex (I)

structure Window where
  l : ℝ
  r : ℝ
  c : ℝ
  k : ℝ
  M : ℝ
  h : ℝ
  K : ℝ
  expense : 0 ≤ M
  small : k ≤ 1
  width : 0 < c
  space : l + 4*c ≤ r

def plan (w : Window) (n : ℕ) := (2 * (n : ℝ) + 1) * w.M

def threshold (w : Window) (n : ℕ) := plan w n / w.c

variable {l r : ℝ} {f : ℝ → ℝ}

theorem below_average (hlr : l < r) (hf : ContinuousOn f (Icc l r))
    {A : ℝ} (b : (∫ x in l..r, f x) ≤ A) :
    ∃ x ∈ Icc l r, f x ≤ A / (r-l) := by
  obtain ⟨x, hx, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hf
  have t := intervalIntegral.integral_mono_on (μ := volume) (a := l) (b := r) (f := fun _ => f x) (g := f) hlr.le
    intervalIntegrable_const (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hlr.le]))
    (fun _ hy => h hy)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at t
  exact ⟨x, hx, (le_div_iff₀ (sub_pos.mpr hlr)).mpr (t.trans b)⟩

theorem room (w : Window) : w.l ≤ w.r := by linarith [w.width, w.space]

theorem floor_le (w : Window) (n : ℕ) : w.M ≤ plan w n := by
  have := w.expense
  unfold plan
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) this]

theorem threshold_pos (w : Window) (n : ℕ) : 0 ≤ threshold w n :=
  div_nonneg (w.expense.trans (floor_le w n)) w.width.le

theorem shrink (w : Window) :
    Tendsto (fun n : ℕ => (1/2 : ℝ)^n * threshold w n) atTop (𝓝 0) := by
  have a := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  convert ((((a.const_mul 2).add b).mul_const w.M).div_const w.c) using 1
  · ext n
    dsimp only [threshold, plan]
    ring
  · simp

def Horizon (w : Window) := Icc (w.r - w.c) w.r

theorem horizon_sub (w : Window) : Horizon w ⊆ Icc w.l w.r :=
  Icc_subset_Icc (by linarith [w.width, w.space]) le_rfl

theorem right_id (w : Window) : Stretch w.l w.r w.k (w.r - w.c) w.r id :=
  stretch_id w.small (by linarith [w.width, w.space]) le_rfl

theorem left_endpoint {w : Window} {G : ℝ → ℝ}
    (b : Budget w.l w.r w.k w.M G) (n : ℕ) :
    ∃ x ∈ Icc w.l (w.l+w.c), G x ≤ threshold w n := by
  have h := lt_add_of_pos_right w.l w.width
  have e : w.l + w.c ≤ w.r := by linarith [w.width, w.space]
  have t := below_average h (b.cont.mono (Icc_subset_Icc le_rfl e))
    ((b.bound _ _ le_rfl h.le e _ (stretch_id w.small le_rfl e)).trans (floor_le w n))
  simpa [threshold] using t

end SlopeSelection

#print axioms SlopeSelection.below_average
#print axioms SlopeSelection.room
#print axioms SlopeSelection.floor_le
#print axioms SlopeSelection.threshold_pos
#print axioms SlopeSelection.shrink
#print axioms SlopeSelection.horizon_sub
#print axioms SlopeSelection.right_id
#print axioms SlopeSelection.left_endpoint
