import XuGap.BoostGeometry
import XuGap.OffsetTransfer
import XuGap.SpatialBox
import XuGap.WavePlateau

/-!
# Inserting a boosted spatial transfer box under a four-dimensional test

Use one plane wave expansion for both translations. The second
variable is a spatial translation in the boosted frame.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {E τ s j : ℝ}

def shellShift (τ : ℝ) :=
  translateBy (τ⁻¹ • ContinuousLinearMap.id ℝ Momentum)

theorem shellShift_cont (τ : ℝ) : Continuous (shellShift τ) :=
  (ContinuousLinearMap.adjoint
    (τ⁻¹ • ContinuousLinearMap.id ℝ Momentum)).continuous.const_smul (-(2*π))

theorem shellShift_phase (τ : ℝ) (g : 𝓢(Momentum, ℂ)) (k : Momentum) :
    (∫ x, inverseKernel g x * offsetPhase k (shellShift τ x)) = g (τ⁻¹ • k) :=
  rescaled_phase g (τ⁻¹ • ContinuousLinearMap.id ℝ Momentum) k

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def shellRead (g : 𝓢(Momentum, ℂ)) (τ : ℝ) (A : Momentum → Y) :=
  ∫ x, inverseKernel g x • A (shellShift τ x)

def shellCost (g : 𝓢(Momentum, ℂ)) := ∫ x, ‖inverseKernel g x‖

theorem shellCost_nonneg (g : 𝓢(Momentum, ℂ)) : 0 ≤ shellCost g :=
  integral_nonneg fun _ => norm_nonneg _

theorem shellRead_norm (g : 𝓢(Momentum, ℂ)) (τ : ℝ) {A : Momentum → Y}
    {M : ℝ} (ha : ∀ x, ‖A x‖ ≤ M) : ‖shellRead g τ A‖ ≤ shellCost g * M :=
  convolution_L1 volume _ (inverseKernel g).integrable (fun _ => ha _)

structure BoostOrbit (E : ℝ) (A : Momentum → Spatial → Y) where
  axes : Momentum ≃ₗᵢ[ℝ] Momentum
  time : ∀ k, axes k 0 = k 0
  waves : FiniteWaves Momentum Y
  bound : ℝ
  bounded : ∀ n x y, ‖waves.eval n (fun k =>
    offsetPhase k x * spatialPhase (boostSpace E (axes k)) y)‖ ≤ bound
  limit : ∀ x y, Tendsto (fun n => waves.eval n (fun k =>
    offsetPhase k x * spatialPhase (boostSpace E (axes k)) y)) atTop (𝓝 (A x y))

variable {A : Momentum → Spatial → Y} {R : ℝ} [CompleteSpace Y]

theorem BoostOrbit.insert (w : BoostOrbit E A) (he : 0 < E) (he' : E ≤ 1)
    (ht : 0 < τ) (hr : 0 < R) {g : 𝓢(Momentum, ℂ)} (hs : ∀ k, g k ≠ 0 → ‖k‖ ≤ R) :
    shellRead g τ (fun x => A x 0) = shellRead g τ (fun x =>
      ∫ y, boxKernel spatialKernel (boostWidths E (R*τ)) 0 y • A x y) := by
  have hb := boost_widths_pos he (mul_pos hr ht)
  refine w.waves.plateau (φ := fun x k => offsetPhase k (shellShift τ x))
    (ψ := fun y k => spatialPhase (boostSpace E (w.axes k)) y)
    (inverseKernel g).integrable (boxKernel_integrable spatialKernel hb 0).1 0
    (fun k => (offsetPhase_smooth k).continuous.comp (shellShift_cont τ))
    (fun k => spatialPhase_cont _) (fun k x => by simp [offsetPhase,Complex.norm_exp])
    (fun k y => spatialPhase_norm _ _) (fun k => by simp [spatialPhase])
    (fun n x y => w.bounded n _ y) (fun x y => w.limit _ y) ?_
  intro k hk
  rw [shellShift_phase] at hk
  have h := hs _ hk
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div,
    div_le_iff₀ ht] at h
  rw [boxKernel_phase hb,boxFrequency_plateau hb]
  intro i
  have h' : ‖w.axes k‖ ≤ R*τ := (w.axes.norm_map k).trans_le h
  simpa only [PiLp.zero_apply,sub_zero] using boost_box he he' h' i

end XuGap
