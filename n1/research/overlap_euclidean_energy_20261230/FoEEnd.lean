import FoEOrbit
import FoECold

/-!
# Vacuum translations from positive Euclidean time alone
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex
namespace EuclideanEnergy
variable {T : Theory}

theorem vacuum : VacuumClaim := by
  intro T B b v h x
  exact orbit (T := T) v (annihilate (sign b) v (cold b v h)) x

#print axioms EuclideanEnergy.vacuum
end EuclideanEnergy
