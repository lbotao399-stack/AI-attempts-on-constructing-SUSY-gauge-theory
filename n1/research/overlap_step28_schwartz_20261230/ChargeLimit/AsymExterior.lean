import ChargeLimit.AsymInterior

/-! The complementary integral is exponentially small even after the full dimension power. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Window
variable (D : Window E) (P : Phase A)

def outside (A q : Links E → ℝ) (r : ℝ) (x : Links E) := damped A q r x - D.localPart A q r x

lemma omitted (hr : 1 / D.far P ≤ r) (hm : ‖q x‖ ≤ M) :
    ‖D.outside A q r x‖ ≤ M * Real.exp (-r) := by
  have hm' := (norm_nonneg _).trans hm
  by_cases hx : D.cut x = 1
  · rw [outside,localPart,hx,one_mul,sub_self,norm_zero]
    positivity
  have he := (div_le_iff₀ (D.far_pos P)).mp hr
  have hp := (div_pos one_pos (D.far_pos P)).trans_le hr
  have hb : r ≤ r^2 * increment A x := by
    rw [pow_two,mul_assoc]
    exact le_mul_of_one_le_right hp.le (he.trans (mul_le_mul_of_nonneg_left (D.beyond P hx) hp.le))
  rw [outside,localPart,← one_sub_mul,norm_mul,damped,norm_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (sub_nonneg.mpr (D.cut_le x))]
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (sub_le_self _ (D.cut_nonneg _))).trans
      (mul_le_mul hm (Real.exp_le_exp.mpr (neg_le_neg hb)) (Real.exp_pos _).le hm')

include P in
theorem exterior (hq : Continuous q) :
    Tendsto (fun r : ℝ => r^dim E * ∫ x, D.outside A q r x ∂law E) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (dim E)).mul_const M
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop (1 / D.far P),eventually_gt_atTop (0:ℝ)] with r hr hp
  have hb := norm_integral_le_of_norm_le_const (μ:=law E) (f:=D.outside A q r)
    (C:=M * Real.exp (-r)) (Eventually.of_forall fun x => D.omitted P hr (hM x (mem_univ _)))
  rw [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at hb
  rw [norm_mul,Real.norm_of_nonneg (pow_pos hp _).le]
  exact (mul_le_mul_of_nonneg_left hb (pow_pos hp _).le).trans (le_of_eq (by ring))

end Window

end ChargeLimit.Asymptotic
