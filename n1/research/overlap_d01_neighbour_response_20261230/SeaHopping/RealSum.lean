import SeaHopping.TraceRows

/-! Transfer a finite sum of mixed ordered readings across the single original vacuum divisor. Each integrand uses the actual ordered profiles. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def response (s : ActualU1ResidualStage) (f w : Family s) : ℝ :=
  -(physical s f w).re

include hs in
theorem response_integral {f w : Family s} (hf : Continuous f) (hw : Continuous w) :
    response s f w = (∫ U, (weight s f w U).re ∂links s) / s.Z.re := by
  have hz : (s.Z.re : ℂ) = s.Z := Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  have hi : (∫ U, (weight s f w U).re ∂links s) = (∫ U, weight s f w U ∂links s).re :=
    integral_re (weight_ok hs hf hw)
  rw [response,original hs,Complex.neg_re,neg_neg,mixed,hi]
  conv_lhs => rw [← hz,Complex.div_ofReal_re]

include hs in
theorem add_readings {ι : Type} [Fintype ι] (f w : ι → Family s)
    (hf : ∀ j, Continuous (f j)) (hw : ∀ j, Continuous (w j)) :
    (∑ j, response s (f j) (w j)) =
      (∫ U, ∑ j, (weight s (f j) (w j) U).re ∂links s) / s.Z.re := by
  simp_rw [fun j => response_integral hs (hf j) (hw j)]
  have hi (j : ι) : Integrable (fun U => (weight s (f j) (w j) U).re) (links s) :=
    (weight_ok hs (hf j) (hw j)).re
  rw [integral_finset_sum Finset.univ (fun j _ => hi j),
    Finset.sum_div]

include hs in
theorem floor_readings {ι : Type} [Fintype ι] (f w : ι → Family s)
    (hf : ∀ j, Continuous (f j)) (hw : ∀ j, Continuous (w j))
    {r : ℝ} (b : ∀ U, Active s.reference.beta U s.mass →
      r ≤ ∑ j, (pairing (center U s.mass) (f j U) (w j U)).re) :
    r ≤ ∑ j, response s (f j) (w j) := by
  rw [add_readings hs f w hf hw]
  apply (le_div_iff₀ (stage_positive s hs)).mpr
  rw [← sea_total,← integral_const_mul]
  have hi (j : ι) : Integrable (fun U => (weight s (f j) (w j) U).re) (links s) :=
    (weight_ok hs (hf j) (hw j)).re
  apply integral_mono ((sea_integrable s).const_mul _)
    (integrable_finset_sum _ (fun j _ => hi j))
  intro U
  simp only [weight,Complex.re_ofReal_mul,← Finset.mul_sum]
  by_cases e : sea s U = 0
  · simp [e]
  rw [mul_comm r]
  exact mul_le_mul_of_nonneg_left (b U (sea_active s hs e)) (sea_nonneg s hs U)

#print axioms XuGap.SeaHopping.response
#print axioms XuGap.SeaHopping.response_integral
#print axioms XuGap.SeaHopping.add_readings
#print axioms XuGap.SeaHopping.floor_readings

end XuGap.SeaHopping
