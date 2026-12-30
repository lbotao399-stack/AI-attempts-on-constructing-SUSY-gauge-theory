import TwistedVacuum.TwoSides

/-! All four oriented quadratic actions. Both mixed creation-removal terms have a minus sign. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem odd_cancel (p : Bool) (i : Q) : klein Q * act p i * klein Q = -act p i := by
  rw [klein_odd,neg_mul,Matrix.mul_assoc,klein_unit,mul_one]

theorem first_first (p q : Bool) (i j : Q) (X : Carrier Q) :
    (first p i * first q j) X = act p i * act q j * X := by
  rw [ContinuousLinearMap.mul_apply,first_apply,first_apply,mul_smul_comm,smul_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,odd_cancel,neg_mul_neg,Complex.I_mul_I,
    neg_mul,neg_mul,neg_smul,one_smul,neg_neg]

theorem second_second (p q : Bool) (i j : Q) (X : Carrier Q) :
    (secondSide p i * secondSide q j) X = (holePhase p * holePhase q) • (X * (act q j * act p i)) := by
  rw [ContinuousLinearMap.mul_apply,second_apply,second_apply,mul_smul_comm,smul_mul_assoc,
    smul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,klein_unit,one_mul,Matrix.mul_assoc]

theorem first_second (p q : Bool) (i j : Q) (X : Carrier Q) :
    (first p i * secondSide q j) X = (Complex.I * holePhase q) • (act p i * X * act q j) := by
  rw [ContinuousLinearMap.mul_apply,first_apply,second_apply,mul_smul_comm,smul_smul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,odd_cancel,neg_mul,neg_mul,neg_mul,
    neg_smul,smul_neg,neg_neg]

theorem second_first (p q : Bool) (i j : Q) (X : Carrier Q) :
    (secondSide p i * first q j) X = -(Complex.I * holePhase p) • (act q j * X * act p i) := by
  rw [ContinuousLinearMap.mul_apply,second_apply,first_apply,mul_smul_comm,smul_mul_assoc,
    smul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,klein_unit,one_mul,mul_neg,
    mul_comm (holePhase p)]

theorem opposite_add (p q : Bool) (i j : Q) : first p i * secondSide q j +
    secondSide q j * first p i = 0 := by
  ext1 X
  rw [ContinuousLinearMap.add_apply,first_second,second_first,neg_smul,
    add_neg_cancel,ContinuousLinearMap.zero_apply]

#print axioms TwistedVacuum.odd_cancel
#print axioms TwistedVacuum.first_first
#print axioms TwistedVacuum.second_second
#print axioms TwistedVacuum.first_second
#print axioms TwistedVacuum.second_first
#print axioms TwistedVacuum.opposite_add

end TwistedVacuum
end
