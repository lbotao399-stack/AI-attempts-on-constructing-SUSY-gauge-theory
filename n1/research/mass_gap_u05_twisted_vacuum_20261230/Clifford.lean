import TwistedVacuum.Spin

/-! Reflection in any lattice direction reverses chirality and swaps the normal projectors. -/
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

theorem rotate_other {a μ : Fin 4} (h : μ ≠ a) :
    rotateSpin a * gammaSpin μ = gammaSpin μ * rotateSpin a := by
  rw [rotateSpin,neg_mul,mul_neg,Matrix.mul_assoc,grading_gamma,mul_neg,
    neg_neg,← Matrix.mul_assoc,gamma_cliff _ _ h.symm,neg_mul,Matrix.mul_assoc]

theorem rotate_normal (a : Fin 4) :
    rotateSpin a * gammaSpin a = -(gammaSpin a * rotateSpin a) := by
  rw [rotateSpin,neg_mul,mul_neg,Matrix.mul_assoc,grading_gamma,mul_neg,neg_neg]

theorem rotate_grading (a : Fin 4) :
    rotateSpin a * gradingSpin = -(gradingSpin * rotateSpin a) := by
  rw [rotateSpin,neg_mul,mul_neg,neg_neg,← Matrix.mul_assoc gradingSpin,
    grading_gamma,neg_mul]

theorem grading_project (a : Fin 4) (k : Bool) :
    projector a k * gradingSpin = gradingSpin * projector a (!k) := by
  cases k <;>
    simp [projector,parity,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,grading_gamma]

theorem hop_star (a : Fin 4) (k : Bool) : star (hopping a k) = hopping a (!k) := by
  rw [hopping,star_neg,star_mul,grading_star,projector_star,grading_project,hopping]

theorem commute_project {a μ : Fin 4} (h : μ ≠ a) (k : Bool) :
    rotateSpin a * projector μ k = projector μ k * rotateSpin a := by
  simp only [projector,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,
    mul_one,one_mul,rotate_other h]

theorem swap_project (a : Fin 4) (k : Bool) :
    rotateSpin a * projector a k = projector a (!k) * rotateSpin a := by
  cases k <;>
    simp [projector,parity,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,rotate_normal]

theorem commute_hop {a μ : Fin 4} (h : μ ≠ a) (k : Bool) :
    rotateSpin a * hopping μ k = -(hopping μ k * rotateSpin a) := by
  rw [hopping,mul_neg,← Matrix.mul_assoc,rotate_grading,neg_mul,neg_mul,neg_neg,neg_neg,
    Matrix.mul_assoc,Matrix.mul_assoc,commute_project h]

theorem swap_hop (a : Fin 4) (k : Bool) :
    rotateSpin a * hopping a k = -(hopping a (!k) * rotateSpin a) := by
  rw [hopping,hopping,mul_neg,← Matrix.mul_assoc,rotate_grading,neg_mul,neg_mul,neg_neg,neg_neg,
    Matrix.mul_assoc,Matrix.mul_assoc,swap_project]

#print axioms TwistedVacuum.rotate_other
#print axioms TwistedVacuum.rotate_normal
#print axioms TwistedVacuum.rotate_grading
#print axioms TwistedVacuum.grading_project
#print axioms TwistedVacuum.hop_star
#print axioms TwistedVacuum.commute_project
#print axioms TwistedVacuum.swap_project
#print axioms TwistedVacuum.commute_hop
#print axioms TwistedVacuum.swap_hop

end TwistedVacuum
end
