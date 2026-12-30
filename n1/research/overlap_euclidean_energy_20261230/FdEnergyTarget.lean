import FdEnergyClaim

/-!
# The common-domain energy conclusion from compact weak identities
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

def EnergyTarget : Prop :=
  ∀ {T : Theory} (W : Submodule ℂ T.U.smooth), T.U.SpectrumIn forwardCone →
    Core T W → Bound T → WeakStar T W → WeakMove T W →
    Adjoints T ∧ Translations T ∧ Commutator T ∧ EnergyBound T

#print axioms FieldReconstruction.EnergyTarget
end FieldReconstruction
