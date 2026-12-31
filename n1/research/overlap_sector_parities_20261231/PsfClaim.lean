import PsnClaim

/-!
# Two infinite parity spaces in the mixture and almost every sector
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
variable {P : Programme} {E : Euclid P}

def Both (T : Theory) : Prop := ∀ p, ¬FiniteDimensional ℂ (wing T p)

def SourceClaim : Prop :=
  ∀ {T : Theory}, ChargeLaws T → FieldInjective T → T.F ≠ 0 → Both T

def SymClaim : Prop := ∀ {T : Theory}, SYM T → Both T

def All (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ D : Decomposition (P.limit s).T, Decomposes D →
    ∀ᵐ a ∂D.μ, NoNumber (D.F a).theory ∧ FieldInjective (D.F a).theory ∧ Both (D.F a).theory

def SectorClaim : Prop :=
  ∀ {P : Programme}, P.CurrentMultiplet → P.FieldsInSectors → All P

def MixtureClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    P.Supercharges → P.CurrentMultiplet →
    ∀ s, EnergyZero (P.limit s).T → Both (P.limit s).T

#print axioms ParitySectors.Both
#print axioms ParitySectors.SourceClaim
#print axioms ParitySectors.SymClaim
#print axioms ParitySectors.All
#print axioms ParitySectors.SectorClaim
#print axioms ParitySectors.MixtureClaim
end ParitySectors
