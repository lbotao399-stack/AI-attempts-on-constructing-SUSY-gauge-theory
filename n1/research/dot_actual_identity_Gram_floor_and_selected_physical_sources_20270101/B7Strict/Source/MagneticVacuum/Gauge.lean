import LatticeDag.PeriodicAlgebra
import XuGap.ActualU2GaugeMass

/-! The double-cover lift of the constant identity links stays at the identity. The transition matrices still act on the spinor. -/

noncomputable section
set_option maxHeartbeats 3000000
open Filter Topology MeasureTheory LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU2GaugeMass LatticeDag.Periodic
open scoped Matrix Matrix.Norms.L2Operator
namespace MagneticVacuum

variable {n : ℕ} [NeZero n]

theorem flat_lift : Magnetic.lift (identityConfig n) = identityConfig (2*n) := by
  funext l
  simp [Magnetic.lift, identityConfig]

theorem gauge_pos (β : ℝ) : 0 < Magnetic.gaugeDensity β (identityConfig n) := by
  unfold Magnetic.gaugeDensity
  rw [flat_lift]
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun μ _ => Finset.prod_pos fun ν _ => ?_
  split
  · have hpl : plaquette (identityConfig (2*n)) (Magnetic.embed x) μ ν = (1 : Mat2) := by
      unfold plaquette identityConfig
      change (1:Mat2)*1*star 1*star 1=1
      simp
    rw [hpl, plaquetteWeight]
    exact mul_pos (Real.exp_pos _) collar_identity_positive
  · exact one_pos

end MagneticVacuum

#print axioms MagneticVacuum.flat_lift
#print axioms MagneticVacuum.gauge_pos
