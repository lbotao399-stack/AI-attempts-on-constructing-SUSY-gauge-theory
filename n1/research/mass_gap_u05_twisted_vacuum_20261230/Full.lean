import TwistedVacuum.RealValue

/-! The unprojected microscopic SU(2) comparison with magnetic seams on the last exits. -/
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

def integralA (n : ℕ) [NeZero n] (β u m : ℝ) : ℂ :=
  ∫ U : Config n, (gaugeDensity β U : ℂ) *
    value (bitFermions occupation) (wilsonH U) u m ∂linkMeasure n

def integralP (n : ℕ) [NeZero n] (β u m : ℝ) : ℂ :=
  ∫ U : Config n, (Magnetic.gaugeDensity β U : ℂ) *
    value (bitFermions occupation) (Magnetic.wilsonH U) u m ∂linkMeasure n

theorem real_A (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    integralA n β u m = (heatA n β u m : ℂ) := by
  simpa only [mixedIntegral,original_density,zWeight,mixed_A,gauged,physicalWeight,
    comparison,integralA,heatA,value,functional] using mixed_real hn hb hu m ∅

theorem real_P (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    integralP n β u m = (heatP n β u m : ℂ) := by
  simpa only [mixedIntegral,magnetic_density,zWeight,mixed_P,gauged,physicalWeight,
    comparison,integralP,heatP,value,functional] using mixed_real hn hb hu m Finset.univ

theorem full_bound (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ‖integralP n β u m‖ ≤ (integralA n β u m).re := by
  rw [real_A hn hb hu,real_P hn hb hu,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  exact thermal_bound hn hb hu m

#print axioms TwistedVacuum.integralA
#print axioms TwistedVacuum.integralP
#print axioms TwistedVacuum.real_A
#print axioms TwistedVacuum.real_P
#print axioms TwistedVacuum.full_bound

end TwistedVacuum
end
