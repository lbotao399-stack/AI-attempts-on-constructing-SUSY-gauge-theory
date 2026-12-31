import ChargeLimit.DiskIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Gaussian regularization of a real one-parameter orbit. Its
complex shift is entire in each bounded scalar matrix element. -/
noncomputable section
open Filter Complex MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Wedge

def heat (a : ℝ) (u : ℂ) (t : ℝ) : ℂ := exp (-((t:ℂ)-a*u)^2)

lemma heat_shift (a : ℝ) (u : ℂ) (r t : ℝ) :
    heat a (u+r) (t+a*r) = heat a u t := by
  unfold heat
  push_cast
  ring_nf

lemma heat_zero (a t : ℝ) : heat a 0 t = ↑(Real.exp (-1*t^2)) := by
  simp [heat]

def heatBound (R t : ℝ) := Real.exp (R^2) * Real.exp (-(1/2:ℝ)*t^2)

lemma bound_integrable (R : ℝ) : Integrable (heatBound R) :=
  (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)).const_mul _

lemma heat_norm (a : ℝ) (u : ℂ) (t : ℝ) {R : ℝ} (h : ‖(a:ℂ)*u‖ ≤ R) :
    ‖heat a u t‖ ≤ heatBound R t := by
  let w := (a:ℂ)*u
  have hq : ‖w‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [← Complex.normSq_eq_norm_sq,normSq_apply] at hq
  change ‖exp (-((t:ℂ)-w)^2)‖ ≤ _
  rw [norm_exp,heatBound,← Real.exp_add,Real.exp_le_exp]
  simp only [pow_two,neg_re,mul_re,sub_re,sub_im,ofReal_re,ofReal_im]
  nlinarith [sq_nonneg (t - 2*w.re)]

lemma heat_dominated (a : ℝ) {v : ℝ → ℂ} (hv : Continuous v) {C : ℝ}
    (hb : ∀ t, ‖v t‖ ≤ C) :
    Differentiable ℂ fun u => ∫ t : ℝ, heat a u t * v t := by
  rw [← differentiableOn_univ]
  apply Ordered.integral_on_open isOpen_univ
  · intro u _
    apply ((bound_integrable ‖(a:ℂ)*u‖).mul_const C).mono'
      (Continuous.aestronglyMeasurable (by unfold heat; fun_prop))
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul (heat_norm _ _ _ le_rfl) (hb t) (norm_nonneg _)
      ((norm_nonneg _).trans (heat_norm _ _ _ le_rfl))
  · filter_upwards with t
    exact (show Differentiable ℂ (fun u => heat a u t * v t) by unfold heat; fun_prop).differentiableOn
  intro u _
  obtain ⟨R,hR⟩ := (isCompact_closedBall u 1).exists_bound_of_continuousOn
    (f:=fun z => (a:ℂ)*z) (by fun_prop)
  refine ⟨1,_,one_pos,Set.subset_univ _,(bound_integrable R).mul_const C,?_⟩
  filter_upwards with t
  intro z hz
  rw [norm_mul]
  exact mul_le_mul (heat_norm _ _ _ (hR z hz)) (hb t) (norm_nonneg _)
    ((norm_nonneg _).trans (heat_norm _ _ _ (hR z hz)))

end ChargeLimit.Wedge
