import FamFinal
import FamTest
import ChsEnd
import StressSamples.Result

/-!
# One selected stress report and a single central resolution suffice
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

open LatticeGap.U13 StressReadings StressSamples

theorem sampled : StressClaim := by
  intro P op D X o d
  obtain ⟨u,G,g,_,v⟩ := ordered_data d
  refine ⟨u,G,g,?_⟩
  intro E p n b
  obtain ⟨l,_,_,t⟩ := v p
  have fo := fieldOperators_of_leaves l Recon.closedLeaves b.chosen
  have tie := tie_of_leaves l Recon.closedLeaves b.chosen
  obtain ⟨S,r,e,j,hr,_⟩ := programme_test tie fo
  refine ⟨S,r,e,j,hr,?_⟩
  intro s h z C k
  have st := (sharp_test tie s (fo s).2 (S s) (hr s) (e s) (j s)).1.mpr z
  have f := Recon.builtLattice _ _ l b.chosen s
  exact t s _ f (dynamics d g l b s h st) C k

#print axioms ReconstructedSectors.sampled
end ReconstructedSectors
