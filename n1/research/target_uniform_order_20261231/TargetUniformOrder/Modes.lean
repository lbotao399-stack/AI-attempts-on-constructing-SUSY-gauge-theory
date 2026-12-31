import TargetUniformOrder.Carrier

/-! The positive Fourier character, with the sign of the inverse transform. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
open scoped FourierTransform RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def wave (x ξ : E) : ℂ := (Real.fourierChar ⟪ξ,x⟫ : ℂ)

theorem wave_norm (x ξ : E) : ‖wave x ξ‖ = 1 := Circle.norm_coe _

theorem wave_continuous (x : E) : Continuous (wave x) := by
  unfold wave
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inversion (x : E) (f : TestSpace E) :
    ∫ ξ : E, wave x ξ * (𝓕 f) ξ = f x := by
  have h := congrArg (fun y : TestSpace E => y x) (FourierPair.fourierInv_fourier_eq (F := TestSpace E) f)
  change (𝓕⁻ (𝓕 f)) x = f x at h
  rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at h
  simpa only [Circle.smul_def,smul_eq_mul,wave] using h

theorem wave_integrable (x : E) (f : TestSpace E) :
    Integrable (fun ξ : E => wave x ξ * f ξ) := by
  refine f.integrable.norm.mono ((wave_continuous x).mul f.continuous).aestronglyMeasurable ?_
  filter_upwards with ξ
  simp only [norm_mul,wave_norm,one_mul,norm_norm,le_refl]

end
end TargetReconstruction.UniformOrder
