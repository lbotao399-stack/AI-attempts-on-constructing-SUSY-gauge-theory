import TargetUniformOrder.Carrier

/-! Polynomial decay of the Fourier transform, in finitely many original test seminorms. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
open scoped FourierTransform RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def transformed (e : E ≃L[ℝ] X) : TestSpace X →L[ℂ] TestSpace E :=
  (fourierCLM ℂ (TestSpace E)).comp (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e)

theorem pull (e : E ≃L[ℝ] X) (p : ℕ) :
    ∃ (s : Orders) (C : ℝ), 0 ≤ C ∧ ∀ (f : TestSpace X) (ξ : E),
      (1 + ‖ξ‖)^p * ‖transformed e f ξ‖ ≤ C * gauge s f := by
  let t := Finset.Iic (p,0)
  let q := (gauge (X := E) t).comp (transformed e).toLinearMap
  obtain ⟨s,C,_,hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ X ℂ) q
    ((gauge_continuous t).comp (transformed e).continuous)
  refine ⟨s,2^p * (C : ℝ),by positivity,fun f ξ => ?_⟩
  have h : gauge t (transformed e f) ≤ (C : ℝ) * gauge s f := Seminorm.le_def.mp hC f
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^p))
  simpa only [norm_iteratedFDeriv_zero] using!
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (p,0)) le_rfl le_rfl (transformed e f) ξ

end
end TargetReconstruction.UniformOrder
