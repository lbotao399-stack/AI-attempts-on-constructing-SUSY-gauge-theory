import TwistedVacuum.Sign
import TwistedVacuum.TwoCopies

/-! Domination at full evolution time for every choice of unit signs. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I Z : Type} [Fintype I]
variable [DecidableEq I] {J : Type} [Fintype J]
variable [Nonempty I]


def twisted (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I)
    (s : J → ℝ) : Z → Z → ℝ :=
  reading (fun x y => exponential (signed A D s x y) (U x * (U y)ᴴ)) L i

theorem signed_tested (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I)
    (s : J → ℝ) (h : ∀ j, s j * s j = 1) :
    Tested (doubled (amplitude A D U L i) (twisted A D U L i s)) := by
  have e : doubled (amplitude A D U L i) (twisted A D U L i s) =
      amplitude (liftOp A) (lifted D s) (liftOp U) (liftOp L) i := by
    funext x y
    unfold doubled amplitude twisted reading evolve
    rw [lift_generator _ _ _ h]
    split <;> rfl
  rw [e]
  exact positive_flow _ _ _ _ _

#print axioms TwistedVacuum.twisted
#print axioms TwistedVacuum.signed_tested

end TwistedVacuum
end
