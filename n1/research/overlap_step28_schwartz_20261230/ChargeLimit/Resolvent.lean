import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The Cauchy transform of an integrable density extends across an
open interval on which the density vanishes. -/
noncomputable section
open Set Filter MeasureTheory Complex Metric
open scoped Topology
namespace ChargeLimit.Spectrum
variable {g : ℝ → ℂ} {z : ℂ} {r : ℝ}

def cauchy (g : ℝ → ℂ) (z : ℂ) := ∫ t : ℝ, g t / ((t:ℂ) - z)

def Gap (g : ℝ → ℂ) (z : ℂ) (r : ℝ) :=
  ∀ t : ℝ, g t ≠ 0 → r ≤ ‖(t:ℂ) - z‖

lemma gap_of_nonreal (g : ℝ → ℂ) (z : ℂ) : Gap g z |z.im| := by
  intro t _
  simpa only [sub_im,ofReal_im,zero_sub,abs_neg] using abs_im_le_norm ((t:ℂ)-z)

lemma Gap.near (h : Gap g z r) {w : ℂ} (hw : w ∈ ball z (r/2)) : Gap g w (r/2) := by
  intro t ht
  rw [Metric.mem_ball,dist_eq_norm] at hw
  have he := norm_add_le ((t:ℂ)-w) (w-z)
  rw [sub_add_sub_cancel] at he
  linarith [h t ht]

lemma quotient_integrable (hc : Continuous g) (hi : Integrable g)
    (hr : 0 < r) (h : Gap g z r) : Integrable fun t : ℝ => g t / ((t:ℂ)-z) := by
  refine (hi.norm.div_const r).mono' ((hc.measurable.div (by fun_prop)).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun t => ?_
  by_cases ht : g t = 0
  · simp [ht]
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hr (h t ht)

lemma quotient_deriv {w : ℂ} (hr : 0 < r) (h : Gap g w r) (t : ℝ) :
    HasDerivAt (fun y : ℂ => g t / ((t:ℂ)-y)) (g t / ((t:ℂ)-w)^2) w := by
  by_cases ht : g t = 0
  · simpa [ht] using hasDerivAt_const w (0:ℂ)
  have hn := norm_pos_iff.mp (hr.trans_le (h t ht))
  simpa using! (hasDerivAt_const w (g t)).div ((hasDerivAt_id' w).const_sub (t:ℂ)) hn

lemma cauchy_diff (hc : Continuous g) (hi : Integrable g)
    (hr : 0 < r) (h : Gap g z r) : DifferentiableAt ℂ (cauchy g) z := by
  have hp : 0 < r/2 := half_pos hr
  have hm (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => g t / ((t:ℂ)-w)) volume :=
    (hc.measurable.div (by fun_prop)).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun t : ℝ => g t / ((t:ℂ)-z)^2) volume :=
    (hc.measurable.div (by fun_prop)).aestronglyMeasurable
  have hb (t : ℝ) (w : ℂ) (hw : w ∈ ball z (r/2)) :
      ‖g t / ((t:ℂ)-w)^2‖ ≤ ‖g t‖ / (r/2)^2 := by
    by_cases ht : g t = 0
    · simp [ht]
    rw [norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hp.le (h.near hw t ht) 2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=fun w : ℂ => fun t : ℝ => g t / ((t:ℂ)-w))
    (F':=fun w : ℂ => fun t : ℝ => g t / ((t:ℂ)-w)^2)
    (bound:=fun t => ‖g t‖ / (r/2)^2) (ball_mem_nhds z hp)
    (Eventually.of_forall hm) (quotient_integrable hc hi hr h) hm'
    (Eventually.of_forall hb) (hi.norm.div_const _)
    (Eventually.of_forall fun t w hw => quotient_deriv hp (h.near hw) t)).2.differentiableAt

end ChargeLimit.Spectrum
