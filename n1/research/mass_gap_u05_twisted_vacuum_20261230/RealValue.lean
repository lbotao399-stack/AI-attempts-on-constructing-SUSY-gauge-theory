import TwistedVacuum.Cancellation
import TwistedVacuum.Thermal

/-! Reality is after Haar integration and requires no pointwise sign assertion. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

def mixedIntegral (n : ℕ) [NeZero n] (β u m : ℝ) (S : Axes) : ℂ :=
  ∫ U : Config n, (density β S U : ℂ) * zWeight u m S U ∂linkMeasure n

theorem mixed_real (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u)
    (m : ℝ) (S : Axes) :
    mixedIntegral n β u m S = (gauged β S (physicalWeight (n := n) u m S) : ℂ) := by
  haveI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  let f := fun U : Config n => (density β S U : ℂ) * zWeight u m S U
  have h : Continuous f := (Complex.continuous_ofReal.comp
    (density_cont β S)).mul (z_cont u m S)
  have hi : Integrable f (linkMeasure n) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [Complex.ofReal_re]
    refine (integral_re hi).symm.trans ?_
    unfold gauged
    apply integral_congr_ae
    filter_upwards with U
    change (f U).re = _
    simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rfl
  · rw [Complex.ofReal_im]
    refine (integral_im hi).symm.trans ?_
    rw [← imaginary_zero hn hb hu m S]
    unfold gauged
    apply integral_congr_ae
    filter_upwards with U
    change (f U).im = _
    simp only [f,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

#print axioms TwistedVacuum.mixedIntegral
#print axioms TwistedVacuum.mixed_real

end TwistedVacuum
end
