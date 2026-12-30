import AeoClaim

/-!
# A comparison using only the two native free field models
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

def FreeRanks : Prop :=
  ∀ n : ℕ, freeM.d n + finrank ℂ ↥(freeNull ⊓ Label.dim n) = finrank ℂ (Label.dim n)

def FreeIndependent : Prop :=
  ∀ n : ℕ, ∃ F : freeM.X n →ₗ[ℂ] Label.dim n,
    ∀ u, (F u : Label) ∈ freeNull → u = 0

def RanksClaim : Prop :=
  ∀ {P : Programme} {E : Euclid P}, Nonempty (Selection P.R) →
    LatticeFacts P E → Chosen P E → FreeLimit P E → P.VacuumEnergyZero →
    RingSplit.ShortDistanceFrame freeM P →
    (FieldEquations P E ↔ FreeRanks) ∧ (FieldEquations P E ↔ FreeIndependent)

#print axioms SourcedLimits.FreeRanks
#print axioms SourcedLimits.FreeIndependent
#print axioms SourcedLimits.RanksClaim
end SourcedLimits
