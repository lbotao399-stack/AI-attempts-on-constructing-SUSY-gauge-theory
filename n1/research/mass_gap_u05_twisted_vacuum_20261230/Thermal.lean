import TwistedVacuum.Invariant

/-! Finite comparison at arbitrary nonnegative time and any real mass in the paired ket. -/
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

def heatA (n : ℕ) [NeZero n] (β u m : ℝ) : ℝ :=
  ∫ U : Config n, gaugeDensity β U *
    functional (bitFermions occupation) (wilsonH U) u m ∂linkMeasure n

def heatP (n : ℕ) [NeZero n] (β u m : ℝ) : ℝ :=
  ∫ U : Config n, Magnetic.gaugeDensity β U *
    functional (bitFermions occupation) (Magnetic.wilsonH U) u m ∂linkMeasure n

theorem thermal_bound (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    |heatP n β u m| ≤ heatA n β u m := by
  have h := auxiliary_bound hn hb (physical_auxiliary hu m hn)
  simpa only [physicalWeight,comparison,mixed_A,mixed_P,heatP,heatA] using h

theorem thermal_nonnegative (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    0 ≤ heatA n β u m := (abs_nonneg _).trans (thermal_bound hn hb hu m)

#print axioms TwistedVacuum.heatA
#print axioms TwistedVacuum.heatP
#print axioms TwistedVacuum.thermal_bound
#print axioms TwistedVacuum.thermal_nonnegative

end TwistedVacuum
end
