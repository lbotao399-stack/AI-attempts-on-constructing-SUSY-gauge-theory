import HbsExpand

/-!
# All entries and all labels along the same sequence
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem table : TableClaim := by
  intro T V ι a b c m F e h L A v x y
  unfold form
  refine (tendsto_finset_sum _ (fun i _ => tendsto_finset_sum _ (fun j _ =>
    (tendsto_const_nhds (x := conj (e.repr x i))).mul
      ((tendsto_const_nhds (x := e.repr y j)).mul (v i j))))).congr ?_
  intro q
  change (∑ i, ∑ j, conj (e.repr x i) * (e.repr y j * entry F (h q) (L q) e i j)) = _
  rw [left_sum F (h q) (L q) e x y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [right_sum F (h q) (L q) e (e i) y,Finset.mul_sum]
  rfl

#print axioms SectorMoments.table
end SectorMoments
