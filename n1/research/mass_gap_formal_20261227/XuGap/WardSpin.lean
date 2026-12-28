import XuGap.ChartActions
import XuGap.OperatorLocality

/-!
# The Hermitian Ward variation as four phased multiplet transformations
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (S : Superalgebra D)

theorem gradedAction_sum {R : Type*} [Ring R] [Algebra ℂ R]
    (A B X : R) (p : Bool) :
    gradedAction (A+B) p X = gradedAction A p X + gradedAction B p X := by
  cases p <;> simp only [gradedAction_even,gradedAction_odd,add_mul,mul_add] <;> abel

theorem Superalgebra.ward_combination (z : ℂ) (p : Bool) (X : Module.End ℂ D) :
    descentPhase • gradedDiff (S.spin z) X p =
      S.undotted 0 p X + z • S.undotted 1 p X +
        (S.dotted 0 p X + conj z • S.dotted 1 p X) := by
  have h : gradedDiff (S.spin z) X p = gradedAction (S.spin z) p X := by
    cases p <;> rfl
  rw [h]
  simp only [spin,spinQ,spinBar,gradedAction_sum,gradedAction_scalar,
    undotted,dotted,rotatedAction,LinearMap.smul_apply,smul_add,smul_comm descentPhase z,
    smul_comm descentPhase (conj z)]

#print axioms XuGap.gradedAction_sum
#print axioms XuGap.Superalgebra.ward_combination

end XuGap
