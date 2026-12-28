import D4Bridge.ShapeIntegral

/-! Integrate the derivative of the product. No smooth extension or bound for the observable at the insertion is required. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000

variable {h : SmoothFour} {f : Momentum → ℂ}

theorem integral_partial_zero {g : Momentum → ℂ} {v : Momentum}
    (a : Differentiable ℝ g) (b : Integrable g)
    (c : Integrable (fun x => fderiv ℝ g x v)) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have eq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (v := v) (f := fun _ : Momentum => (1:ℂ)) (g := g)
    (by simp) (by simpa using c) (by simpa using b) (differentiable_const _) a
  simpa using eq

theorem shape_parts {g : Momentum → ℂ} {v : Momentum}
    (s : h ∈ fixedAnnulus) (a : ∀ x, onAnnulus x → DifferentiableAt ℝ f x)
    (b : ∀ x, onAnnulus x → DifferentiableAt ℝ g x)
    (e : ∀ x, onAnnulus x → fderiv ℝ f x v = g x) :
    (∫ x, h.val x * g x) = -(∫ x, (shapePartial v h).val x * f x) := by
  have i := shape_integrable (shape_annulus_deriv v s) a
  have j := shape_integrable s b
  have r : (fun x => fderiv ℝ (fun y => h.val y * f y) x v) =
      fun x => (shapePartial v h).val x * f x + h.val x * g x := by
    funext x
    rw [shape_times_derivative s a]
    by_cases hx : onAnnulus x
    · rw [e x hx]
    · rw [(shape_absent s hx).eq_of_nhds,zero_mul,zero_mul]
  have z := integral_partial_zero (v := v) (shape_times s a) (shape_integrable s a)
    (by rw [r]; exact i.add j)
  rw [r,integral_add i j] at z
  exact eq_neg_of_add_eq_zero_right z

#print axioms XuGap.NativeSchwartz.integral_partial_zero
#print axioms XuGap.NativeSchwartz.shape_parts
end XuGap.NativeSchwartz
