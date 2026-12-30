import PuBase

/-!
# A nontrivial spatial escape in one coordinate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState
namespace SectorPurity
variable {T : Theory}

def ray (t : ℝ) : E4 := EuclideanSpace.single 1 t

theorem escapes :
    Tendsto (fun t : ℝ => √(spaceSq (ray t)) - |ray t 0|) atTop atTop := by
  apply tendsto_id.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [ray,spaceSq,Fin.sum_univ_succ,EuclideanSpace.single_apply,Real.sqrt_sq ht]

#print axioms SectorPurity.ray
#print axioms SectorPurity.escapes
end SectorPurity
