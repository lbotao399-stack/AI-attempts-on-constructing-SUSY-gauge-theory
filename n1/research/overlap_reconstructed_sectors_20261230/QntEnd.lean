import QntJoint

/-!
# A selected central limit with no input of a pre-existing ring relation or mass gap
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

theorem projected : ProjectedClaim := by
  intro P op D X o d
  obtain ⟨u,G,g,_,r⟩ := ordered_data d
  refine ⟨u,G,g,?_⟩
  intro E p n b s e h C k
  obtain ⟨l,_,_,t⟩ := r p
  have f := Recon.builtLattice _ _ l b.chosen s
  exact t s _ f (dynamics d g l b s e h) C k

#print axioms ReconstructedSectors.projected
end ReconstructedSectors
