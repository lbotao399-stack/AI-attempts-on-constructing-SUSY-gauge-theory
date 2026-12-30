import TwistedVacuum.Bilinear
import TwistedVacuum.Full

/-! The finite comparison written using the charge and orientation matrices of the microscopic action. -/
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

def pairSource (n : ℕ) :=
  ∑ i : Seat n, (1/2 : ℂ) • spinForm spinJ (allCreators i)

def comparisonMass (n : ℕ) :=
  ∑ i : Seat n, (-(1/2) : ℂ) • spinForm chargeSpin (centeredX i)

theorem source_eq (n : ℕ) : pairSource n = allPair n := by
  simp only [pairSource,allPair,initial_contraction]

theorem comparisonMass_eq (n : ℕ) :
    comparisonMass n = insertion (bitFermions occupation) := by
  simp only [comparisonMass,mass_contraction,Fintype.sum_prod_type,insertion]

def microscopic (H : Op n) (u m : ℝ) : ℂ :=
  let F := bitFermions (occupation (n := n))
  F.vacuum (exponential (m • comparisonMass n) * exponential (u • quantize F H) *
    (exponential (pairSource n) * emptyProduct n))

omit [NeZero n] in
theorem microscopic_eq (H : Op n) (u m : ℝ) :
    microscopic H u m = value (bitFermions occupation) H u m := by
  rw [microscopic,comparisonMass_eq,source_eq]
  exact plane_eq H u m

theorem plane_bound (hn : EvenBox n) {β u : ℝ} (hb : 0 ≤ β) (hu : 0 ≤ u) (m : ℝ) :
    ‖∫ U : Config n, (Magnetic.gaugeDensity β U : ℂ) *
      microscopic (Magnetic.wilsonH U) u m ∂linkMeasure n‖ ≤
    (∫ U : Config n, (gaugeDensity β U : ℂ) *
      microscopic (wilsonH U) u m ∂linkMeasure n).re := by
  simp_rw [microscopic_eq]
  exact full_bound hn hb hu m

#print axioms TwistedVacuum.pairSource
#print axioms TwistedVacuum.comparisonMass
#print axioms TwistedVacuum.source_eq
#print axioms TwistedVacuum.comparisonMass_eq
#print axioms TwistedVacuum.microscopic
#print axioms TwistedVacuum.microscopic_eq
#print axioms TwistedVacuum.plane_bound

end TwistedVacuum
end
