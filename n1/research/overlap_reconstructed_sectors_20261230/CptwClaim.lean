import DtrClaim
import Mathlib.Probability.Process.PartitionFiltration

/-!
# All readings use the same sequence of finite partitions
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
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

def cellRow (C : Central T) (x : C.Λ) (j : Sample T) (b : T.L × ℂ) (k : ℕ) : ℂ :=
  let D := countablePartitionSet k x
  (C.μ.real D)⁻¹ • eventValue C D j b

def GridTests (C : Central T) : Prop :=
  ∃ A : Set (Sample T), A.Countable ∧ (∀ j ∈ A, CompactSample j) ∧
    ∀ᵐ x ∂C.μ, ∀ n, ∃ S : Finset A, ∀ V ∈ T.dim n, ∀ c : ℂ,
      (∀ j ∈ S, Tendsto (cellRow C x j.val (V,c)) atTop (𝓝 0)) → V = 0

def GridClaim : Prop :=
  ∀ {T : Theory}, LabelSpaces T → Fields T → ∀ C : Central T,
    (∃ F, Fibres C F) → ((GridTests C ↔ FiniteTests C) ∧ (GridTests C ↔ Observable C))

#print axioms SourcedLimits.cellRow
#print axioms SourcedLimits.GridTests
#print axioms SourcedLimits.GridClaim
end SourcedLimits
