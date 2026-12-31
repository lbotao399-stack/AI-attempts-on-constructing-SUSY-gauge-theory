import TargetUniformOrder.Modes
import TargetUniformOrder.Pullback

/-! Fourier inversion for a finite weighted sample with a localizing window. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
open scoped FourierTransform RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {I : Type} [Fintype I]

def symbol (e : E ≃L[ℝ] X) (x : I → X) (w : I → ℂ) (b : X → ℂ) (ξ : E) : ℂ :=
  ∑ i, w i * b (x i) * wave (e.symm (x i)) ξ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem symbol_continuous (e : E ≃L[ℝ] X) (x : I → X) (w : I → ℂ) (b : X → ℂ) :
    Continuous (symbol e x w b) :=
  continuous_finsetSum _ (fun _ _ => continuous_const.mul (wave_continuous _))

theorem read_symbol (e : E ≃L[ℝ] X) (x : I → X) (w : I → ℂ) {K : Set X}
    {b : X → ℂ} (hb : ∀ y ∈ K, b y = 1)
    (f : TestSpace X) (hf : f ∈ testsOn K) :
    (∑ i, w i * f (x i)) = ∫ ξ : E, symbol e x w b ξ * transformed e f ξ := by
  simp only [symbol,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_const_mul]
    let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f
    have h : ∫ ξ : E, wave (e.symm (x i)) ξ * transformed e f ξ = f (x i) := by
      rw [show transformed e f = 𝓕 g from rfl,inversion]
      change f (e (e.symm (x i))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [h]
    by_cases hx : x i ∈ K
    · rw [hb _ hx,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (f := f) (x := x i) (fun ht => hx (hf ht)),mul_zero,mul_zero,mul_zero]
  · exact fun i _ =>
      ((wave_integrable (e.symm (x i)) (transformed e f)).const_mul (b (x i))).const_mul (w i)

end
end TargetReconstruction.UniformOrder
