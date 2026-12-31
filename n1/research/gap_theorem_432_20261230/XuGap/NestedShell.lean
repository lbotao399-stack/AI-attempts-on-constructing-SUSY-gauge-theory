import XuGap.TransferBand

/-!
# Two Fourier tests at different scales on one compressed orbit

The second multiplier is at physical scale one. We take both
limits with the uniform bound of the orbit, before dividing.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    {A : Momentum → Y} {E : ℝ}

theorem offsetPhase_add (k x y : Momentum) :
    offsetPhase k (x+y) = offsetPhase k x * offsetPhase k y := by
  rw [offsetPhase,offsetPhase,offsetPhase,inner_add_left,Complex.ofReal_add,add_mul,
    Complex.exp_add]

theorem shifted_phase_integral (f : 𝓢(Momentum,ℂ)) (τ : ℝ) (k x : Momentum) :
    (∫ y, inverseKernel f y * offsetPhase k (x + shellShift τ y)) =
      offsetPhase k x * f (τ⁻¹ • k) := by
  simp_rw [offsetPhase_add,← shellShift_phase τ f k,← integral_const_mul,
    mul_left_comm (inverseKernel f _) (offsetPhase k x)]

variable (T : TransferBand E A)

include T

theorem TransferBand.modulated (a : RegularBand A) (f : 𝓢(Momentum,ℂ)) (τ : ℝ)
    (x : Momentum) :
    Tendsto (fun n => T.waves.eval n (fun k => offsetPhase k x * f (τ⁻¹ • k)))
      atTop (𝓝 (T.shift x (shellRead f τ A))) ∧
    ∀ n, ‖T.waves.eval n (fun k => offsetPhase k x * f (τ⁻¹ • k))‖ ≤ shellCost f*T.M := by
  have hc (k : Momentum) : Continuous fun y => offsetPhase k (x + shellShift τ y) :=
    (offsetPhase_smooth k).continuous.comp (continuous_const.add (shellShift_cont τ))
  have hi (k : Momentum) :
      Integrable (fun y => inverseKernel f y * offsetPhase k (x + shellShift τ y)) :=
    phase_times (inverseKernel f).integrable (hc k) (fun _ => by simp [offsetPhase,Complex.norm_exp])
  have b := T.waves.test_bound (inverseKernel f).integrable hi
    (fun n y => T.bounded n (x + shellShift τ y))
  have e := T.waves.test (inverseKernel f).integrable hc hi
    (fun n y => T.bounded n (x + shellShift τ y)) (fun y => T.limit (x + shellShift τ y))
  simp only [shifted_phase_integral] at b e
  rw [← T.translate a]
  exact ⟨e,b⟩

theorem TransferBand.double_read (a : RegularBand A) (f d : 𝓢(Momentum,ℂ)) (τ : ℝ) :
    Tendsto (fun n => T.waves.eval n (fun k => d k * f (τ⁻¹ • k)))
      atTop (𝓝 (shellRead d 1 (fun x => T.shift x (shellRead f τ A)))) := by
  have hc (k : Momentum) : Continuous fun x => offsetPhase k (shellShift 1 x) :=
    (offsetPhase_smooth k).continuous.comp (shellShift_cont 1)
  have hi (k : Momentum) :
      Integrable (fun x => inverseKernel d x * (offsetPhase k (shellShift 1 x) * f (τ⁻¹ • k))) := by
    simp_rw [← mul_assoc]
    exact (phase_times (inverseKernel d).integrable (hc k)
      (fun _ => by simp [offsetPhase,Complex.norm_exp])).mul_const _
  have hm (k : Momentum) :
      Continuous fun x => offsetPhase k (shellShift 1 x) * f (τ⁻¹ • k) :=
    (hc k).mul continuous_const
  have e := T.waves.test (inverseKernel d).integrable hm hi
    (fun n x => (T.modulated a f τ (shellShift 1 x)).2 n)
    (fun x => (T.modulated a f τ (shellShift 1 x)).1)

  simp only [← mul_assoc,integral_mul_const,shellShift_phase,inv_one,one_smul] at e
  exact e

theorem TransferBand.multiplier (a : RegularBand A) (f d g : 𝓢(Momentum,ℂ)) (τ : ℝ)
    (h : ∀ k : Momentum, ‖k‖ ≤ 4*E → d k * f (τ⁻¹ • k) = g (τ⁻¹ • k)) :
    shellRead d 1 (fun x => T.shift x (shellRead f τ A)) = shellRead g τ A := by
  refine tendsto_nhds_unique (T.double_read a f d τ) ((T.read g τ).congr' ?_)
  filter_upwards with n
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c : ℂ => c • T.waves.coeff n i) (h _ (T.size n i)).symm

end XuGap
