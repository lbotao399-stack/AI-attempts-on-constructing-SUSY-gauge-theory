import TwistedVacuum.Separate
import TwistedVacuum.BothSides

/-! Exponential of the initial operator applied to the filled-state projection. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q : Type} [Fintype Q] [DecidableEq Q]

def initialVector (r : State Q) (A : Carrier Q) := exponential A * projectorAt r

theorem initial_square (r : State Q) (A : Carrier Q) :
    both (exponential A) (exponential A) (projectorAt r) =
      initialVector r A * (initialVector r A)ᴴ := by
  rw [initialVector,Matrix.conjTranspose_mul,projector_star',both_apply,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (projectorAt _) (projectorAt _),projector_square]

theorem initial_heat (T : Super Q) (A : Carrier Q) (r : State Q)
    (h : ∀ X, T X = A * X + X * Aᴴ) :
    exponential T (projectorAt r) = initialVector r A * (initialVector r A)ᴴ := by
  have e := paired_action T A h 1 (projectorAt r)
  rw [one_smul,one_smul,initial_square] at e
  exact e

#print axioms TwistedVacuum.initialVector
#print axioms TwistedVacuum.initial_square
#print axioms TwistedVacuum.initial_heat

end TwistedVacuum
end
