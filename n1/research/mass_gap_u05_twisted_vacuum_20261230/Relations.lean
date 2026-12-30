import TwistedVacuum.Products

/-! Anticommutation of the two-sided realization. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem first_car (p q : Bool) (i j : Q) :
    first p i * first q j + first q j * first p i =
      contraction (p,i) (q,j) • (1 : Super Q) := by
  ext1 X
  rw [ContinuousLinearMap.add_apply,first_first,first_first,← add_mul]
  have e : act p i * act q j + act q j * act p i =
      contraction (p,i) (q,j) • (1 : Carrier Q) := act_car (p,i) (q,j)
  rw [e,smul_mul_assoc,one_mul,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]

theorem second_car (p q : Bool) (i j : Q) :
    secondSide p i * secondSide q j + secondSide q j * secondSide p i =
      contraction (p,i) (q,j) • (1 : Super Q) := by
  ext1 X
  have e : act p i * act q j + act q j * act p i =
      contraction (p,i) (q,j) • (1 : Carrier Q) := act_car (p,i) (q,j)
  rw [ContinuousLinearMap.add_apply,second_second,second_second,
    mul_comm (holePhase q),← smul_add,← mul_add,add_comm,e,mul_smul_comm,mul_one,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  cases p <;> cases q <;> simp [holePhase,contraction]

theorem sides_letter (r : State Q) (p : Bool) (i : Bool × Q) :
    letter (twoSides r) (p,i) = sideAct p i := by cases p <;> rfl

theorem sides_car (r : State Q) (u v : Letter (Bool × Q)) :
    letter (twoSides r) u * letter (twoSides r) v +
      letter (twoSides r) v * letter (twoSides r) u = contraction u v • (1 : Super Q) := by
  rcases u with ⟨p,k,i⟩
  rcases v with ⟨q,l,j⟩
  rw [sides_letter,sides_letter]
  cases k <;> cases l
  · simpa [sideAct,contraction] using first_car p q i j
  · simp only [sideAct,Bool.false_eq_true,ite_false,ite_true,opposite_add]
    ext1 X
    rw [ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply]
    simp only [contraction,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
      false_and,and_false,ite_false,zero_smul,Ne]
  · rw [add_comm]
    simp only [sideAct,Bool.false_eq_true,ite_false,ite_true,opposite_add]
    ext1 X
    rw [ContinuousLinearMap.zero_apply,ContinuousLinearMap.smul_apply]
    simp only [contraction,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
      false_and,and_false,ite_false,zero_smul,Ne]
  · simpa [sideAct,contraction] using second_car p q i j

#print axioms TwistedVacuum.first_car
#print axioms TwistedVacuum.second_car
#print axioms TwistedVacuum.sides_letter
#print axioms TwistedVacuum.sides_car

end TwistedVacuum
end
