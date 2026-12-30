import RegularPhase

/-!
# The localized scalar Fourier transform for locally integrable fields
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
variable {p : EuclideanSpace ℝ (Fin 4)}

def coverRead (u f : Vec → Fiber) (p : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ∫ x, diracWave p x * ⟪u x,f x⟫_ℂ

theorem regular_pairing (hu : LocallyIntegrable u) (c : Continuous f) (k : HasCompactSupport f) :
    Integrable (fun x => ⟪u x,f x⟫_ℂ) := by
  have h : LocallyIntegrable (fun x => ‖u x‖) := fun x => (hu x).norm
  apply (h.integrable_smul_right_of_hasCompactSupport c.norm k.norm).mono'
    (hu.aestronglyMeasurable.inner c.aestronglyMeasurable)
  exact Eventually.of_forall fun x => norm_inner_le_norm _ _

theorem wave_integrable (hu : LocallyIntegrable u) (p : EuclideanSpace ℝ (Fin 4))
    (c : Continuous f) (k : HasCompactSupport f) :
    Integrable (fun x => diracWave p x * ⟪u x,f x⟫_ℂ) := by
  have h := regular_pairing hu c k
  apply h.mono ((regular_wave p).continuous.aestronglyMeasurable.mul h.1)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,diracWave,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem cover_read_fourier (u f : Vec → Fiber) :
    coverRead u f = 𝓕 (fun y => ⟪u (flatCoordinates y),f (flatCoordinates y)⟫_ℂ) := by
  funext p
  rw [Real.fourierIntegral_eq',coverRead]
  let v := EuclideanSpace.measurableEquiv (Fin 4)
  have a : MeasurePreserving flatCoordinates :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)
  rw [←a.integral_comp (show MeasurableEmbedding flatCoordinates from v.measurableEmbedding)]
  simp only [diracWave,ContinuousLinearEquiv.symm_apply_apply,smul_eq_mul]

theorem cover_read_bound (u f : Vec → Fiber) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖coverRead u f p‖ ≤ ∫ x, ‖⟪u x,f x⟫_ℂ‖ := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,diracWave,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_pairing
#print axioms XuGap.MagneticGrid.wave_integrable
#print axioms XuGap.MagneticGrid.cover_read_fourier
#print axioms XuGap.MagneticGrid.cover_read_bound
