import RnkTest

/-!
# Recovering the null-field rank without a mixture short-distance limit
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList LatticeOpen
open LatticeDag.RingSplit.FreeModel (freeM)

variable {P : Programme} {op : Selection P.R → LatticeDag.Construct.Moves}
    {D : Notes P.tr} {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

open Module LatticeDag.RingSplit

def NullSectorClaim : Prop :=
  ∀ {P : Programme}, SectorFreeLimit P → P.VacuumEnergyZero →
    (∀ s, ∃ D : Decomposition (P.limit s).T, Decomposes D) → P.NullFields

def BoundClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, LatticeFacts P E → Chosen P E →
    P.VacuumEnergyZero → (∀ s, Dynamics (P.limit s).T) → SectorFreeLimit P → P.NullFields

def EquationsClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, Nonempty (Selection P.R) →
    LatticeFacts P E → Chosen P E → P.VacuumEnergyZero →
    (∀ s, Dynamics (P.limit s).T) → ShortDistanceFrame freeM P → SectorFreeLimit P →
      (FieldEquations P E ↔ FreeRanks) ∧ (FieldEquations P E ↔ FreeReadings)

#print axioms SourcedLimits.NullSectorClaim
#print axioms SourcedLimits.BoundClaim
#print axioms SourcedLimits.EquationsClaim
end SourcedLimits
