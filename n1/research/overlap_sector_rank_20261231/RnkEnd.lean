import RnkIndependent

/-!
# The field-equation dimension leaf is a free rank test when the frame exists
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

theorem free_counts : RanksClaim := by
  intro P E u l c f e fr
  have eq := fixed_sizes l c e fr
  have a : FieldEquations P E → FreeRanks := by
    intro h n
    obtain ⟨s⟩ := u
    have z := le_antisymm (null_bound l.points f s n) (h s n)
    rw [← z]
    exact eq s n
  have b : FreeIndependent → FieldEquations P E := by
    intro h s n
    have v := independent_bound h n
    rw [← eq s n] at v
    exact Nat.le_of_add_le_add_left v
  exact ⟨⟨a,fun h => b (independent_of_ranks h)⟩,⟨fun h => independent_of_ranks (a h),b⟩⟩

#print axioms SourcedLimits.free_counts
end SourcedLimits
