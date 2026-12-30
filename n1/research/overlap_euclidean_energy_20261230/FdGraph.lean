import FdApprox
import FdAdjoint

/-!
# The common reconstruction subspace is a core for the closed field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

variable {W : Submodule ℂ T.U.smooth}

theorem in_graph (V : T.L) (f : Test) (v : T.U.smooth) :
    ((v : T.H),(T.field V f v : T.H)) ∈ (op T V f).closure.graph :=
  LinearPMap.le_graph_of_le (op T V f).le_closure ((op T V f).mem_graph v)

theorem restricted (V : T.L) (f : Test) {v : T.U.smooth} (h : v ∈ W) :
    ((v : T.H),(T.field V f v : T.H)) ∈
      ((op T V f).closure.domRestrict (W.map T.U.smooth.subtype)).graph := by
  have t := in_graph V f v
  obtain ⟨y,r,b⟩ := (op T V f).closure.mem_graph_iff.mp t
  have x : (v : T.H) ∈ W.map T.U.smooth.subtype ⊓ (op T V f).closure.domain :=
    ⟨⟨v,h,rfl⟩,LinearPMap.mem_domain_of_mem_graph t⟩
  exact LinearPMap.mem_graph_iff _ |>.mpr
    ⟨⟨v,x⟩,rfl,(LinearPMap.domRestrict_apply (y := y) r.symm).trans b⟩

theorem graph_core (b : Bound T) (r : Core T W) {V : T.L} {f : Test}
    (a : (op T V f).IsClosable) :
    (op T V f).closure.HasCore (W.map T.U.smooth.subtype) := by
  let A := op T V f
  let G := A.closure.domRestrict (W.map T.U.smooth.subtype)
  have c : A.closure.IsClosed := a.closure_isClosed
  have g : G.IsClosable := c.isClosable.leIsClosable LinearPMap.domRestrict_le
  refine ⟨?_,LinearPMap.eq_of_eq_graph ?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (in_graph V f v)
  rw [← g.graph_closure_eq_closure_graph]
  refine le_antisymm
    (G.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) c) ?_
  rw [← a.graph_closure_eq_closure_graph]
  apply Submodule.topologicalClosure_minimal _ _ G.graph.isClosed_topologicalClosure
  intro p t
  obtain ⟨v,rfl⟩ := (op T V f).mem_graph_iff'.mp t
  obtain ⟨u,l,j⟩ := r v
  exact mem_closure_of_tendsto ((hilbert j).prodMk_nhds (inserted b j V f))
    (.of_forall fun n => restricted V f (l n))

#print axioms FieldReconstruction.in_graph
#print axioms FieldReconstruction.restricted
#print axioms FieldReconstruction.graph_core
end FieldReconstruction
