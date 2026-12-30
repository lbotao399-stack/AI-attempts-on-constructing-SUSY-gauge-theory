import TwistedVacuum.LinkChange
import TwistedVacuum.Hop

/-! Full gauge covariance of the partially twisted Wilson matrix. -/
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
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

omit [NeZero n] in
theorem fixed_spin (g : Site n → SU2) (M : SpinM) :
    gaugeFrame g * liftSpin M * star (gaugeFrame g) = liftSpin M := by
  rw [← frame_commutes,Matrix.mul_assoc,frame_out,mul_one]

omit [NeZero n] in
theorem conjugate_spin (g : Site n → SU2) (M : SpinM) (T : Op n) :
    liftSpin M * (gaugeFrame g * T * star (gaugeFrame g)) =
      gaugeFrame g * (liftSpin M * T) * star (gaugeFrame g) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,frame_commutes,Matrix.mul_assoc _ _ T]

theorem motion_gauge (S : Axes) (g : Site n → SU2) (U : Config n) (μ : Fin 4) :
    motion S (gauge S g U) μ = gaugeFrame g * motion S U μ * star (gaugeFrame g) := by
  rw [motion,motion,walk_gauge,star_mul,star_mul,star_star,← Matrix.mul_assoc (gaugeFrame g)
    (star (walk S U μ)),conjugate_spin,conjugate_spin,mul_add,add_mul]

theorem mixed_gauge (S : Axes) (g : Site n → SU2) (U : Config n) :
    mixed S (gauge S g U) = gaugeFrame g * mixed S U * (gaugeFrame g)ᵀ := by
  rw [split_Wilson,split_Wilson,frame_real,mul_add,add_mul,Finset.mul_sum,
    Finset.sum_mul,mul_smul_comm,smul_mul_assoc,chir,fixed_spin]
  simp_rw [motion_gauge]

#print axioms TwistedVacuum.fixed_spin
#print axioms TwistedVacuum.conjugate_spin
#print axioms TwistedVacuum.motion_gauge
#print axioms TwistedVacuum.mixed_gauge

end TwistedVacuum
end
