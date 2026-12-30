import SfrNull
import RnkMatrix

/-!
# The independent free-field criterion uses only the sector limit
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

theorem field_equations_test : EquationsClaim := by
  intro P E sel l c e y fr sf
  have n := sector_bound l c e y sf
  have a : FieldEquations P E → FreeRanks := by
    intro p i
    obtain ⟨s⟩ := sel
    have v := n s i
    rw [(Recon.builtLattice P E l c s).ker] at v
    rw [← le_antisymm v (p s i)]
    exact fixed_sizes l c e fr s i
  have b : FreeIndependent → FieldEquations P E := by
    intro h s i
    have q := independent_bound h i
    rw [← fixed_sizes l c e fr s i] at q
    exact Nat.le_of_add_le_add_left q
  exact ⟨⟨a,fun h => b (independent_of_ranks h)⟩,
    ⟨fun h => finite_readings (independent_of_ranks (a h)),fun h => b (inverse_readings h)⟩⟩

#print axioms SourcedLimits.field_equations_test
end SourcedLimits
