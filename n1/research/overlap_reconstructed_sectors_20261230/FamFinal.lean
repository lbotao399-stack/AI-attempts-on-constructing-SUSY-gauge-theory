import FamMake
import Recon.Proof.Partition

/-!
# Conditional construction from a family of explicit lattices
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
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit
namespace ReconstructedSectors
variable {T : Theory}

open LatticeGap.Xi LatticeDag.NameList
open LatticeDag.RingSplit.FreeModel (freeM)

theorem family_test : FamilyClaim := by
  intro fam j l K lat hK S C₁ h0 hI W form h Q cond rest
  refine final_of_core S h0 hI (h.core lat hK form Recon.partitionHolomorphic)
    family_closed closed_part cond fun δ hδ hQ p c hp hc ch lower => ?_
  obtain ⟨P, p', c', hp', hc', e, op, D, X, n, o, a, d, after⟩ := rest δ hδ hQ p c hp hc ch lower
  have ex : ExplicitLattice P.tr j _ := ExplicitLattice.of_massless e (((lat.explicit δ).sub hp hc).sub hp' hc')
  obtain ⟨t, E, part⟩ := programme P op D X n o (choice_of_massless e (ch.sub hp' hc')) (ex.grid a) d after
  exact ⟨withLimit P t, p', c', hp', hc', e, E, D, auxOf X t, n, fieldsOf o t, part⟩

#print axioms ReconstructedSectors.family_test
end ReconstructedSectors
