import EuhLaplace

/-!
# Holomorphy and closed half-plane continuity of the scalar spectral integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

open Metric

variable (μ : Measure E4) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem measured (z : ℂ) : AEStronglyMeasurable (wave z) μ := by
  apply Continuous.aestronglyMeasurable
  unfold wave
  fun_prop

def slopeWave (x : ℂ) (p : E4) : ℂ := wave x p * (I * ↑(max (p 0) 0))

omit [IsFiniteMeasure μ] in
theorem slope_meas (x : ℂ) : AEStronglyMeasurable (slopeWave x) μ := by
  apply Continuous.aestronglyMeasurable
  unfold slopeWave wave
  fun_prop

omit [IsFiniteMeasure μ] in
theorem ball_bound {z : ℂ} (d : 0 < z.im / 2) :
    ∀ᵐ p ∂μ, ∀ x ∈ ball z (z.im / 2), ‖slopeWave x p‖ ≤ 1 / (z.im / 2) := by
  apply Eventually.of_forall
  intro p x hx
  apply derivative_bound d
  have q := (abs_im_le_norm (x - z)).trans_lt (show ‖x-z‖ < z.im / 2 by rwa [← dist_eq_norm])
  rw [sub_im,abs_lt] at q
  linarith

theorem holomorphic : DifferentiableOn ℂ (fun z => ∫ p, wave z p ∂μ) {z | 0 < z.im} := by
  intro z hz
  change 0 < z.im at hz
  have d : 0 < z.im / 2 := by positivity
  have k : Integrable (wave z) μ := (integrable_const (μ := μ) (1 : ℝ)).mono'
    (measured μ z) (Eventually.of_forall (wave_le hz.le))
  have a := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wave)
    (F' := slopeWave) (bound := fun _ => 1 / (z.im / 2))
    d (Eventually.of_forall (measured μ)) k
    (slope_meas μ z) (ball_bound μ d)
    (integrable_const _) (Eventually.of_forall fun p x _ => wave_deriv x p)
  exact a.2.differentiableAt.differentiableWithinAt

theorem laplace_cont : ContinuousOn (fun z => ∫ p, wave z p ∂μ) {z | 0 ≤ z.im} := by
  apply continuousOn_of_dominated (bound := fun _ => (1 : ℝ))
  · exact fun z _ => measured μ z
  · exact fun _ h => Eventually.of_forall (wave_le h)
  · exact integrable_const _
  · exact Eventually.of_forall fun p z _ => (wave_deriv z p).continuousAt.continuousWithinAt

#print axioms EuclideanHeat.measured
#print axioms EuclideanHeat.slopeWave
#print axioms EuclideanHeat.slope_meas
#print axioms EuclideanHeat.ball_bound
#print axioms EuclideanHeat.holomorphic
#print axioms EuclideanHeat.laplace_cont
end EuclideanHeat
