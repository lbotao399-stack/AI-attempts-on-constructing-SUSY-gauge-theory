import TwistedVacuum.Color

/-! The spin reflection and the complementary spin projectors at the two cuts. -/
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

def parity (k : Bool) : ℂ := if k then -1 else 1

def projector (a : Fin 4) (k : Bool) : SpinM :=
  (1/2:ℂ) • (1 + parity k • gammaSpin a)

def rotateSpin (a : Fin 4) : SpinM := -(gammaSpin a * gradingSpin)

def hopping (a : Fin 4) (k : Bool) : SpinM := -(gradingSpin * projector a k)

theorem complete (a : Fin 4) : projector a true + projector a false = 1 := by
  simp [projector,parity]
  module

theorem projector_star (a : Fin 4) (k : Bool) : star (projector a k) = projector a k := by
  cases k <;> simp [projector,parity,star_smul,gamma_star]

theorem eigenplane (a : Fin 4) (k : Bool) :
    gammaSpin a * projector a k = parity k • projector a k := by
  cases k <;> simp [projector,parity,mul_smul_comm,gamma_sq,mul_add] <;> module

theorem projector_sq (a : Fin 4) (k : Bool) : projector a k * projector a k = projector a k := by
  conv_lhs => lhs; unfold projector
  rw [smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,eigenplane]
  cases k <;> simp [parity] <;> module

theorem rotate_star (a : Fin 4) : star (rotateSpin a) = -rotateSpin a := by
  simp [rotateSpin,gamma_star,grading_star,grading_gamma]

theorem rotate_unit (a : Fin 4) : star (rotateSpin a) * rotateSpin a = 1 := by
  rw [rotateSpin,star_neg,star_mul,grading_star,gamma_star,neg_mul_neg,
    Matrix.mul_assoc,← Matrix.mul_assoc (gammaSpin a),gamma_sq,one_mul,grading_sq]

theorem exit_spin (a : Fin 4) (k : Bool) :
    parity k • hopping a k = -(rotateSpin a * projector a k) := by
  rw [rotateSpin,← neg_eq_iff_eq_neg.mpr (grading_gamma a)]
  simp only [hopping,neg_mul,Matrix.mul_assoc,eigenplane,mul_smul_comm,smul_neg,neg_neg]

#print axioms TwistedVacuum.parity
#print axioms TwistedVacuum.projector
#print axioms TwistedVacuum.rotateSpin
#print axioms TwistedVacuum.hopping
#print axioms TwistedVacuum.complete
#print axioms TwistedVacuum.projector_star
#print axioms TwistedVacuum.eigenplane
#print axioms TwistedVacuum.projector_sq
#print axioms TwistedVacuum.rotate_star
#print axioms TwistedVacuum.rotate_unit
#print axioms TwistedVacuum.exit_spin

end TwistedVacuum
end
