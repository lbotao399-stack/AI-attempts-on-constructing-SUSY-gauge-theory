import FdEnergyTarget
import FdEnergy
import FdStar
import FdMove

/-!
# Energy bounds and the infinitesimal translation law on the reconstructed domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem energy_from_core : EnergyTarget := by
  intro T W s r b h y
  have a := adjoints W r b h
  have m := translations W r b y
  exact ⟨a,m,generator b a m,energy s b a m⟩

#print axioms FieldReconstruction.energy_from_core
end FieldReconstruction
