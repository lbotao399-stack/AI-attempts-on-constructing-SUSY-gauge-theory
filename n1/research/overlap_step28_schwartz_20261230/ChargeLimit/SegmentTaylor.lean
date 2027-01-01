import ChargeLimit.SegmentRules

/-! A symmetric fourth-order bound. The first and third variations cancel without any derivative exchange. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Laplace.Probe (residual residual_smooth residual_vanishes compact pull)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ} {m : ℕ}

variable {f : ℝ → ℝ} {s t : ℝ}

lemma fourth_scalar (hf : ContDiff ℝ ∞ f) (ht : t ≠ 0) :
    ∃ z : ℝ, |z| ≤ |t| ∧ f t - f 0 - _root_.deriv f 0 * t -
      iteratedDeriv 2 f 0 * t^2 / 2 - iteratedDeriv 3 f 0 * t^3 / 6 =
      iteratedDeriv 4 f z * t^4 / 24 := by
  have hs : ContDiff ℝ ((3:ℕ) + 1 : ℕ∞ω) f := by
    simpa only [Nat.cast_add,Nat.cast_one] using contDiff_infty.mp hf (3+1)
  obtain ⟨z,hz,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=3)
    (Ne.symm ht) hs.contDiffOn
  have hh : |z| ≤ |t| := by
    rcases lt_or_gt_of_ne ht with h|h
    · rw [uIoo_of_gt h] at hz
      rw [abs_of_neg hz.2,abs_of_neg h]
      exact neg_le_neg hz.1.le
    rw [uIoo_of_lt h] at hz
    rw [abs_of_pos hz.1,abs_of_pos h]
    exact hz.2.le
  refine ⟨z,hh,?_⟩
  have hu : ∀ n : ℕ, iteratedDerivWithin n f (uIcc 0 t) 0 = iteratedDeriv n f 0 :=
    fun n => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm ht))
      (contDiff_infty.mp hf n).contDiffAt left_mem_uIcc
  rw [taylor_within_apply] at he
  simp only [hu] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

lemma fourth_one (hf : ContDiff ℝ ∞ f)
    (hb : ∀ z : ℝ, |z| ≤ |t| → |iteratedDeriv 4 f z| ≤ A) :
    |f t - f 0 - _root_.deriv f 0 * t - iteratedDeriv 2 f 0 * t^2 / 2 -
      iteratedDeriv 3 f 0 * t^3 / 6| ≤ A * t^4 / 24 := by
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨z,hz,he⟩ := fourth_scalar hf ht
  rw [he,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t^4),
    abs_of_pos (by norm_num : (0:ℝ) < 24)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb z hz) (by positivity))
    (by norm_num)

theorem fourth_symmetric (hf : ContDiff ℝ ∞ f)
    (hb : ∀ z : ℝ, |z| ≤ |t| → |iteratedDeriv 4 f z| ≤ A) :
    |f t + f (-t) - 2*f 0 - iteratedDeriv 2 f 0 * t^2| ≤ A * t^4 / 12 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (fourth_one hf hb)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (fourth_one (t:=-t) hf (by rwa [abs_neg]))
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end ChargeLimit.BoxLaw
