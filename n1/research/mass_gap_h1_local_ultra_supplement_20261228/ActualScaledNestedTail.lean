/- Independent Lean4.19 trust-zero replay on pinned a726649...: EXIT0, no warnings, all seven declarations allowed logic axioms only, Dec28. -/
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

theorem actual_offsetPhase_add (k x y : Momentum) :
    offsetPhase k (x+y) = offsetPhase k x * offsetPhase k y := by
  rw [offsetPhase,offsetPhase,offsetPhase,inner_add_left,Complex.ofReal_add,add_mul,
    Complex.exp_add]

theorem actual_shifted_phase_integral (f : 𝓢(Momentum,ℂ)) (τ : ℝ) (k x : Momentum) :
    (∫ y, inverseKernel f y * offsetPhase k (x + shellShift τ y)) =
      offsetPhase k x * f (τ⁻¹ • k) := by
  simp_rw [actual_offsetPhase_add,← shellShift_phase τ f k,← integral_const_mul,
    mul_left_comm (inverseKernel f _) (offsetPhase k x)]

variable (T : TransferBand E A)
include T

theorem TransferBand.actual_modulated (a : RegularBand A) (f : 𝓢(Momentum,ℂ)) (τ : ℝ)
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
  simp only [actual_shifted_phase_integral] at b e
  rw [← T.translate a]
  exact ⟨e,b⟩

theorem TransferBand.double_read_scaled (a : RegularBand A) (f d : 𝓢(Momentum,ℂ)) (τ σ : ℝ) :
    Tendsto (fun n => T.waves.eval n (fun k => d (σ⁻¹ • k) * f (τ⁻¹ • k)))
      atTop (𝓝 (shellRead d σ (fun x => T.shift x (shellRead f τ A)))) := by
  have hc (k : Momentum) : Continuous fun x => offsetPhase k (shellShift σ x) :=
    (offsetPhase_smooth k).continuous.comp (shellShift_cont σ)
  have hi (k : Momentum) :
      Integrable (fun x => inverseKernel d x * (offsetPhase k (shellShift σ x) * f (τ⁻¹ • k))) := by
    simp_rw [← mul_assoc]
    exact (phase_times (inverseKernel d).integrable (hc k)
      (fun _ => by simp [offsetPhase,Complex.norm_exp])).mul_const _
  have e := T.waves.test (inverseKernel d).integrable (fun k => (hc k).mul continuous_const) hi
    (fun n x => (T.actual_modulated a f τ (shellShift σ x)).2 n)
    (fun x => (T.actual_modulated a f τ (shellShift σ x)).1)
  simpa only [← mul_assoc,integral_mul_const,shellShift_phase] using e

theorem TransferBand.multiplier_scaled (a : RegularBand A) (f d g : 𝓢(Momentum,ℂ)) (τ σ : ℝ)
    (h : ∀ k : Momentum, ‖k‖ ≤ 4*E → d (σ⁻¹ • k) * f (τ⁻¹ • k) = g (σ⁻¹ • k)) :
    shellRead d σ (fun x => T.shift x (shellRead f τ A)) = shellRead g σ A := by
  refine tendsto_nhds_unique (T.double_read_scaled a f d τ σ) ((T.read g σ).congr' ?_)
  filter_upwards with n
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c : ℂ => c • T.waves.coeff n i) (h _ (T.size n i)).symm

#print axioms XuGap.actual_offsetPhase_add
#print axioms XuGap.actual_shifted_phase_integral
#print axioms XuGap.TransferBand.actual_modulated
#print axioms XuGap.TransferBand.double_read_scaled
#print axioms XuGap.TransferBand.multiplier_scaled

theorem TransferBand.multiplier_scaled_norm (a : RegularBand A)
    (f d g : 𝓢(Momentum,ℂ)) (τ σ : ℝ)
    (h : ∀ k : Momentum, ‖k‖ ≤ 4*E →
      d (σ⁻¹ • k) * f (τ⁻¹ • k) = g (σ⁻¹ • k)) :
    ‖shellRead g σ A‖ ≤ shellCost d * ‖shellRead f τ A‖ := by
  rw [← T.multiplier_scaled a f d g τ σ h]
  apply shellRead_norm
  intro x
  exact ((T.shift x).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (T.norm x))

theorem TransferBand.tail_of_scaled_factor (a : RegularBand A)
    (f d g : 𝓢(Momentum,ℂ)) (τ σ : ℕ → ℝ)
    (h : ∀ n k, ‖k‖ ≤ 4*E →
      d ((σ n)⁻¹ • k) * f ((τ n)⁻¹ • k) = g ((σ n)⁻¹ • k))
    (ht : Tendsto (fun n => shellRead f (τ n) A) atTop (𝓝 0)) :
    Tendsto (fun n => shellRead g (σ n) A) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => T.multiplier_scaled_norm a f d g _ _ (h n)) ?_
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mp ht).const_mul (shellCost d)

#print axioms XuGap.TransferBand.multiplier_scaled_norm
#print axioms XuGap.TransferBand.tail_of_scaled_factor

end XuGap
