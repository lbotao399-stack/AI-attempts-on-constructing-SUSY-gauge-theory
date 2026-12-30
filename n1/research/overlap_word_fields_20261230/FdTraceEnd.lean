import FdTraceTests
import FdTraceBound
import FdTraceRealClaim
import FdPlaneEnd

/-!
# Integrate the spatial insertion with genuine time slices on the smooth graph
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem spatial_read : SpatialRead := by
  intro T I E J A c r b t v w
  obtain ⟨x,u⟩ := near_exists c (T.U.move (-clock t) v)
  obtain ⟨y,l⟩ := near_exists c (T.U.move (-clock t) w)
  have h := graph_of_near u
  have k := graph_of_near l
  refine ⟨x,y,h,k,fun V f => ?_⟩
  have p := plane_limit b V (Deriv.tr (-clock t) f) h k
  exact p.congr (fun n => r V _ (x n) (y n))

theorem spatial_field : SpatialClaim := by
  intro T I E J s c b h k
  exact plane_field E (traceKernel J) s c (trace_estimate b)
    (trace_zero J) (trace_star h) (trace_move k)

#print axioms FieldReconstruction.spatial_read
#print axioms FieldReconstruction.spatial_field
end FieldReconstruction
