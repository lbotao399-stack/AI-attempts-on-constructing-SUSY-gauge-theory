import D4Bridge.AnnularShape
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integrate a smooth shape against an observable defined only near its support. The zero extension of the product has a global derivative. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000

variable {h : SmoothFour} {f : Momentum → ℂ}

def onAnnulus (x : Momentum) := 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2

theorem shape_absent {x : Momentum} (s : h ∈ fixedAnnulus) (hx : ¬onAnnulus x) :
    h.val =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
  by_cases a : ‖x‖ < 1
  · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds a)] with y hy
    exact s y (.inl hy)
  have b : 2 < ‖x‖ := lt_of_not_ge fun b => hx ⟨le_of_not_gt a,b⟩
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds b)] with y hy
  exact s y (.inr hy)

theorem shape_times (s : h ∈ fixedAnnulus)
    (a : ∀ x, onAnnulus x → DifferentiableAt ℝ f x) :
    Differentiable ℝ (fun x => h.val x * f x) := by
  intro x
  by_cases hx : onAnnulus x
  · exact (shape_differentiable h x).mul (a x hx)
  apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
  filter_upwards [shape_absent s hx] with y hy
  simp [hy]

theorem shape_integrable (s : h ∈ fixedAnnulus)
    (a : ∀ x, onAnnulus x → DifferentiableAt ℝ f x) :
    Integrable (fun x => h.val x * f x) := by
  apply (shape_times s a).continuous.integrable_of_hasCompactSupport
  exact (shape_annulus_compact s).mul_right

theorem shape_times_derivative (s : h ∈ fixedAnnulus)
    (a : ∀ x, onAnnulus x → DifferentiableAt ℝ f x) (v x : Momentum) :
    fderiv ℝ (fun y => h.val y * f y) x v =
      (shapePartial v h).val x * f x + h.val x * fderiv ℝ f x v := by
  by_cases hx : onAnnulus x
  · rw [fderiv_mul (shape_differentiable h x) (a x hx),shape_derivative]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have h₀ := shape_absent s hx
  have g₀ : (fun y => h.val y * f y) =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    filter_upwards [h₀] with y hy
    simp [hy]
  rw [g₀.fderiv_eq,shape_derivative,h₀.fderiv_eq,h₀.eq_of_nhds]
  simp

#print axioms XuGap.NativeSchwartz.onAnnulus
#print axioms XuGap.NativeSchwartz.shape_absent
#print axioms XuGap.NativeSchwartz.shape_times
#print axioms XuGap.NativeSchwartz.shape_integrable
#print axioms XuGap.NativeSchwartz.shape_times_derivative
end XuGap.NativeSchwartz
