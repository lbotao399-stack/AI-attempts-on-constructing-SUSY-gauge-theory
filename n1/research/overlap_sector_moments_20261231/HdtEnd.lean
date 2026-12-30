import HdtClaim
import HdcProj

/-!
# The sector variance vanishes without interchanging the two limits
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem decay : DecayClaim := by
  intro T V ι a b m e h L A r t pos mean v
  obtain ⟨κ,u,f⟩ := v
  intro i j ε hε
  obtain ⟨B,l,g⟩ := f i j
  obtain ⟨k,hk⟩ := (g.eventually (gt_mem_nhds
    (show ‖A i j‖ ^ 2 < ‖A i j‖ ^ 2 + ε from lt_add_of_pos_right _ hε))).exists
  have s : B k - ‖A i j‖ ^ 2 < ε := sub_lt_iff_lt_add.mpr (by rwa [add_comm])
  have z := (l k).sub ((mean i j).norm.pow 2)
  filter_upwards [z.eventually (gt_mem_nhds s)] with q hq
  have p : UnitMass (atTime κ r k q) := heat_mass u (mul_pos (by positivity) (pos q))
  refine ⟨atTime κ r k q,p,?_⟩
  rw [four_two t _ _ _ _ p]
  exact hq

#print axioms SectorMoments.decay
end SectorMoments
