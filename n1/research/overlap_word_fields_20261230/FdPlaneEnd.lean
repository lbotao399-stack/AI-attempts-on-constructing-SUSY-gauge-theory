import FdPlaneSym
import FdPlaneSpace
import FdSharpEnd
import EbWExtend

/-!
# The unique sharp-time form and the field defined by its real-time integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory} {I : Type}

theorem plane_extension : PlaneExtension := by
  intro T I E K c d
  obtain ⟨A,⟨r,b⟩,u⟩ := WordEstimate.extend E K c d
  exact ⟨A,⟨r,b,plane_trace c r b,plane_star c r b,plane_move c r b⟩,
    fun G i => u G ⟨i.1,i.2.1⟩⟩

theorem graph_total (B : T.U.BorelCalculus) {W : Submodule ℂ T.U.smooth}
    (c : Core T W) : LocalCore.Total T.U W := by
  intro x
  refine closure_minimal ?_ isClosed_closure (smooth_dense B x)
  intro y hy
  obtain ⟨u,j,k⟩ := c ⟨y,hy⟩
  exact mem_closure_of_tendsto (hilbert k) (Eventually.of_forall fun n => ⟨u n,j n,rfl⟩)

theorem plane_field_unique {E : I → T.U.smooth} {A : MatrixForm T} {F G : OperatorField T}
    (p : PlaneField E A F) (q : PlaneField E A G) : F = G := by
  refine LinearMap.ext fun V => LinearMap.ext fun h => LinearMap.ext fun v => Move.ext_weak T.U ?_
  intro w
  exact (p.1 V h v w).2.trans (q.1 V h v w).2.symm

theorem plane_field : PlaneClaim := by
  intro T I E K s c d q a m
  obtain ⟨A,⟨r,b,i,j,k⟩,-⟩ := plane_extension E K c d
  obtain ⟨F,⟨g,h,u,w,z,e,l⟩,-⟩ := sharp_field A s (i.mp q) b (j.mp a) (k m)
  obtain ⟨B⟩ := Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound) T.H T.U s
  have o : PlaneField E A F := ⟨g,h,u,w,z,e,l _ (graph_total B c) c⟩
  exact ⟨A,⟨r,b,F,o,fun _ n => plane_field_unique n o⟩,
    fun _ n => WordEstimate.unique c n.1 r n.2.1 b⟩

#print axioms FieldReconstruction.plane_extension
#print axioms FieldReconstruction.graph_total
#print axioms FieldReconstruction.plane_field_unique
#print axioms FieldReconstruction.plane_field
end FieldReconstruction
