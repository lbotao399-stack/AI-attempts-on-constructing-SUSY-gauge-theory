import ChargeLimit.SlideLimit

/-! Retain an extra fraction of the action to pay for a differentiated exponential. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

theorem reserve (D : Phase N) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ F, |D.change t F| ≤ action 1 F / 4 + ε * t ^ 2 := by
  apply uniform
  intro F
  by_cases hF : F = 1
  · subst F
    have h : |D.b 0 1| < ε/2 := by rw [D.flat,abs_zero]; exact half_pos hε
    filter_upwards [continuousAt_snd.eventually (D.stationary _ (half_pos hε)),
      D.second.cont.abs.continuousAt.eventually (gt_mem_nhds h)] with z hx hy
    rw [abs_of_nonneg (sq_nonneg _),pow_one,div_mul_eq_mul_div,mul_div_assoc] at hx
    exact (Phase.young hε hx hy.le _).trans_eq (by ring)
  have hp : 0 < action 1 F := (Laplace.nonneg _ _).lt_of_ne
    fun he => hF (Laplace.isolated he.symm)
  have he : Continuous (fun z : ℝ × Space N => action 1 z.2 / 4 + ε * z.1 ^ 2) :=
    (((Laplace.action_cont _).comp continuous_snd).div_const 4).add
      (continuous_const.mul (continuous_fst.pow 2))
  have h0 : |D.change 0 F| < action 1 F / 4 + ε * (0:ℝ)^2 := by
    rw [D.zero,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    positivity
  exact (Tendsto.eventually_lt
    (D.cont.cont.abs.tendsto (0,F)) (he.tendsto (0,F)) h0).mono fun _ => le_of_lt

lemma expdiff (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  have he := Real.one_le_exp_iff.mpr (abs_nonneg x)
  obtain h|h := le_total 0 x
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr h)),abs_of_nonneg h]
    have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hf
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr h))]
  apply le_trans _ (le_mul_of_one_le_right (abs_nonneg x) he)
  rw [abs_of_nonpos h]
  linarith only [Real.add_one_le_exp x]

lemma outward {Y : ℝ} (hb : 0 < β) (ha0 : 0 ≤ a) (ha : κ * t ^ 2 ≤ a)
    (hd : |x| ≤ a/4 + κ/32 * t^2) (hl : Real.exp (-(2*(κ/32 * size β t))) ≤ Y) :
    Real.exp |-β*x| * Real.exp (-β*a) * Real.exp (β*a/8) ≤ Y * Real.exp (-(β/2)*a) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le)
  rw [abs_mul,abs_neg,abs_of_pos hb,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,size]
  linarith only [mul_le_mul_of_nonneg_left ha hb.le, mul_nonneg hb.le ha0,mul_le_mul_of_nonneg_left hd hb.le]

end Insertion

end ChargeLimit.Thermal
