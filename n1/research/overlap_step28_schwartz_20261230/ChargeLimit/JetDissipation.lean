import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The positive scalar shift suppresses the remote endpoint.
Only a lower bound for the difference is needed. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Jets
variable {s t r c M δ : ℝ} {f g u v : ℝ → ℝ} {n m : ℕ}

lemma decreasing (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < t → g t ≤ 0) : AntitoneOn f (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => hg x (interior_subset hx))

theorem positive_shift (hc : 0 < c)
    (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < t → g t ≤ c*f t)
    (hm : ∀ t, 0 < t → M ≤ f t) (ht : 0 < t) : 0 ≤ f t := by
  let d := fun r => Real.exp (-(c*r)) * f r
  have he (r : ℝ) (hr : 0 < r) :
      HasDerivAt d (Real.exp (-(c*r)) * (g r - c*f r)) r := by
    have hz := (((hasDerivAt_id' r).const_mul c).neg.exp).mul (hd r hr)
    simp only [Pi.neg_apply,mul_one] at hz
    convert hz using 1 <;> first | rfl | ring
  have ha := decreasing he (fun r hr =>
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hg r hr)))
  have hw : Tendsto (fun r : ℝ => Real.exp (-(c*r))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have hz := hw.mul_const M
  rw [zero_mul] at hz
  apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (-(c*t)))
  refine le_of_tendsto hz ?_
  filter_upwards [eventually_ge_atTop t] with r hr
  have hp := ht.trans_le hr
  exact (mul_le_mul_of_nonneg_left (hm r hp) (Real.exp_pos _).le).trans
    (ha ht hp hr)

end ChargeLimit.Heat.Jets
