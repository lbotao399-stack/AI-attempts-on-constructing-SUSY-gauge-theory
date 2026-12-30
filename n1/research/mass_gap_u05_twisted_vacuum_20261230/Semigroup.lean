import TwistedVacuum.Euler

/-! Real operator exponentials in their norm topology. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def exponential (B : A) := NormedSpace.exp ℝ B

theorem exponential_limit (B C : A) :
    Tendsto (fun n => corrected B C n ^ n) atTop (𝓝 (exponential B)) := corrected_limit B C

#print axioms TwistedVacuum.exponential
#print axioms TwistedVacuum.exponential_limit

end TwistedVacuum
end
