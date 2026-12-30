import MshClaim
import RawEnd
import CutEnd
import Recon.Proof.LatticeTranslation

/-!
# Reconstruction, uniqueness and a single selected central test from the ordered data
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

theorem supply_mesh {P : Programme} {op D X o} (a : OrderedData P op D X o) :
    Large P op D X o :=
  ⟨a.grid,a.renorm,a.contact,a.filled,a.reflection,a.many,a.mass,
    Recon.latticeTranslation P.R,a.turns,a.kernel⟩

theorem ordered_data : OrderedDataClaim := by
  intro P op D X o a
  obtain ⟨u,G,g,y,r⟩ := reduction (supply_mesh a)
  refine ⟨u,G,g,y,?_⟩
  intro E q
  obtain ⟨b,k⟩ := r q
  refine ⟨b,k,?_,fun s M v => at_selection b k s v⟩
  intro s
  obtain ⟨M,f,l,w,i,c,d,_⟩ := selected b k s
  refine ⟨M,f,l,w,i,c,fun C => ?_⟩
  obtain ⟨F,z⟩ := d C
  exact ⟨F,z,fun H j => (twins f.spaces z.1.1 j).mono fun _ t => t.2.1⟩

#print axioms ReconstructedSectors.supply_mesh
#print axioms ReconstructedSectors.ordered_data
end ReconstructedSectors
