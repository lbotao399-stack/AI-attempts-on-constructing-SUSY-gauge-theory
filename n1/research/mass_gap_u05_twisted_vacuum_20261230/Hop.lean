import TwistedVacuum.Mixed
import TwistedVacuum.Spin

/-! Isolate the forward and backward Wilson terms before taking half-lattice blocks. -/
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
theorem lift_sum (A B : SpinM) :
    liftSpin (n := n) (A + B) = liftSpin A + liftSpin B := by
  ext i j
  simp only [liftSpin,Matrix.add_apply]
  split <;> simp

omit [NeZero n] in
theorem lift_scale (z : ℂ) (A : SpinM) :
    liftSpin (n := n) (z • A) = z • liftSpin A := by
  ext i j
  simp only [liftSpin,Matrix.smul_apply]
  split <;> simp

def motion (S : Axes) (U : Config n) (μ : Fin 4) : Op n :=
  liftSpin (hopping μ true) * walk S U μ + liftSpin (hopping μ false) * star (walk S U μ)

theorem isolate (S : Axes) (U : Config n) (μ : Fin 4) :
    chir * ((1 - (1/2:ℂ) • (walk S U μ + star (walk S U μ))) +
      liftSpin (gammaSpin μ) * ((1/2:ℂ) • (walk S U μ - star (walk S U μ)))) =
      chir + motion S U μ := by
  simp only [motion,chir,hopping,projector,parity,ite_true,Bool.false_eq_true,
    ite_false,liftSpin_neg,← liftSpin_mul,lift_scale,lift_sum,liftSpin_one]
  simp only [mul_add,mul_sub,add_mul,sub_mul,neg_mul,mul_neg,one_mul,mul_one,
    mul_smul_comm,smul_mul_assoc,neg_smul,one_smul,Matrix.mul_assoc]
  module

theorem split_Wilson (S : Axes) (U : Config n) :
    mixed S U = (3:ℂ) • chir + ∑ μ, motion S U μ := by
  rw [mixed,mul_add,mul_neg,mul_one,Finset.mul_sum]
  simp_rw [isolate]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  module

#print axioms TwistedVacuum.lift_sum
#print axioms TwistedVacuum.lift_scale
#print axioms TwistedVacuum.motion
#print axioms TwistedVacuum.isolate
#print axioms TwistedVacuum.split_Wilson

end TwistedVacuum
end
