import PsdClaim

/-!
# A single nonzero supercharge forces infinite dimension in both parities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ParitySectors

variable {T : Theory} {v : T.H} {p : Bool}
variable {α : Fin 2} {u : T.U.smooth}

def ChargeClaim : Prop :=
  ∀ {T : Theory}, ChargeLaws T → ∀ {p : Bool}, FiniteDimensional ℂ (wing T p) →
    ∀ α, T.Q α = 0 ∧ T.Qb α = 0

def InfiniteClaim : Prop :=
  ∀ {T : Theory}, ChargeLaws T → (∃ α, T.Q α ≠ 0) →
    ∀ p, ¬FiniteDimensional ℂ (wing T p)

#print axioms ParitySectors.ChargeClaim
#print axioms ParitySectors.InfiniteClaim
end ParitySectors
