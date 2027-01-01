import ReadingFit.Removal

/-! Smooth numerator and denominator near zero momentum in four variables, for every finite width and convolution order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

variable (M j : ℕ) [NeZero M] (θ : ℝ)

omit [NeZero M] in
theorem smooth_scale : ContDiffAt ℝ ∞ (scale M) 0 :=
  contDiffAt_pi.mpr fun μ => (coord 0 μ).div_const _

omit [NeZero M] in
theorem smooth_low : ContDiffAt ℝ ∞ (fun p => low (scale M p)) 0 :=
  ((smooth_omega _).add (smooth_k _)).comp 0 (smooth_scale M)

omit [NeZero M] in
theorem smooth_high : ContDiffAt ℝ ∞ (fun p => high (scale M p)) 0 :=
  ((smooth_omega _).sub (smooth_k _)).comp 0 (smooth_scale M)

omit [NeZero M] in
theorem smooth_wave (μ : Fin 4) : ContDiffAt ℝ ∞ (fun p => wave (scale M p) μ) 0 :=
  (contDiffAt_pi.mp (smooth_scale M) μ).sin

omit [NeZero M] in
theorem smooth_factor : ContDiffAt ℝ ∞ (factor M j θ) 0 :=
  contDiffAt_const.mul (((smooth_cover M _).comp 0 (smooth_scale M)).pow _)

theorem smooth_numerator (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun p => numerator M j θ p μ) 0 :=
  ((smooth_low M).mul (smooth_rest M j θ μ)).add
    ((smooth_factor M j θ).mul (smooth_wave M μ))

theorem smooth_denom : ContDiffAt ℝ ∞ (denom M j θ) 0 := by
  have s : ContDiffAt ℝ ∞ (fun p => sq (uRest M j θ p)) 0 :=
    ContDiffAt.sum fun i _ => (smooth_rest M j θ i).pow _
  have v : ContDiffAt ℝ ∞ (fun p => pairing (wave (scale M p)) (uRest M j θ p)) 0 :=
    ContDiffAt.sum fun i _ => (smooth_wave M i).mul (smooth_rest M j θ i)
  have f := smooth_factor M j θ
  exact (((smooth_low M).mul (contDiffAt_const.add s)).add
    ((contDiffAt_const.mul f).mul v)).add ((f.pow 2).mul (smooth_high M))

end ReadingFit

#print axioms ReadingFit.smooth_scale
#print axioms ReadingFit.smooth_low
#print axioms ReadingFit.smooth_high
#print axioms ReadingFit.smooth_wave
#print axioms ReadingFit.smooth_factor
#print axioms ReadingFit.smooth_numerator
#print axioms ReadingFit.smooth_denom
