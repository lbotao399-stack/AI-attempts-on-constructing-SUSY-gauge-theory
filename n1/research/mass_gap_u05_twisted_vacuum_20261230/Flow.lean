import TwistedVacuum.Dynamics
import TwistedVacuum.Semigroup

/-! Gram positivity of the full exponential on a pair of finite half-spaces. -/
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


def evolve (A : Z → Mat I) (D : J → Z → Mat I) (U : Z → Z → Mat I) (x y : Z) :=
  exponential (generator A D x y) (U x y)

theorem evolves (A : Z → Mat I) (D : J → Z → Mat I)
    {U : Z → Z → Mat I} (h : Squares U) : Squares (evolve A D U) := by
  apply squares_limit
    (Y := fun n x y => (layer A D n x y ^ n) (U x y))
    (fun n => iterated A D n n h)
  intro x y
  let e : Map I →L[ℝ] Mat I := ContinuousLinearMap.apply ℝ (Mat I) (U x y)
  exact (e.continuous.tendsto _).comp
    (exponential_limit (generator A D x y) (both (A x) (A y)))

def amplitude (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I) : Z → Z → ℝ :=
  reading (evolve A D (fun x y => U x * (U y)ᴴ)) L i

theorem positive_flow (A : Z → Mat I) (D : J → Z → Mat I) (U L : Z → Mat I) (i : I) :
    Tested (amplitude A D U L i) := evolves A D (square_kernel U) L i

#print axioms TwistedVacuum.evolve
#print axioms TwistedVacuum.evolves
#print axioms TwistedVacuum.amplitude
#print axioms TwistedVacuum.positive_flow

end TwistedVacuum
end
