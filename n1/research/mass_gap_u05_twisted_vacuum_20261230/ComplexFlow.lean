import TwistedVacuum.Adjoint
import TwistedVacuum.Kernel

/-! The complex signed reading is Hermitian even for negative channel weights. -/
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

def complexFlow (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I)
    (s : J → ℝ) (x y : Z) : ℂ :=
  both (L x) (L y) (exponential (signed A D s x y) (U x * (U y)ᴴ)) i i

theorem complex_swap (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I)
    (i : I) (s : J → ℝ) (x y : Z) :
    conj (complexFlow A D U L i s x y) = complexFlow A D U L i s y x := by
  let W := exponential (signed A D s x y) (U x * (U y)ᴴ)
  change (both (L x) (L y) W)ᴴ i i = _
  rw [both_flip]
  dsimp only [W]
  rw [star_exp _ _ (signed_flip A D s x y),Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  rfl

#print axioms TwistedVacuum.complexFlow
#print axioms TwistedVacuum.complex_swap

end TwistedVacuum
end
