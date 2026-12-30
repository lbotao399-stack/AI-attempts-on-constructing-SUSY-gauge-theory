import QlBasic

/-!
# Restrict the closed operator to the original compact span
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {A : Module.End ℂ T.U.smooth}

def spanIn (T : Theory) : Submodule ℂ T.H := T.localVectors.map T.U.smooth.subtype

theorem span_mem {v : T.U.smooth} (h : v ∈ T.localVectors) : (v : T.H) ∈ spanIn T :=
  ⟨v,h,rfl⟩

theorem span_le (A : Module.End ℂ T.U.smooth) : spanIn T ≤ (op T A).closure.domain := by
  rintro _ ⟨v,_,rfl⟩
  exact LinearPMap.mem_domain_of_mem_graph
    (LinearPMap.le_graph_of_le (op T A).le_closure (op_mem A v))

theorem local_graph (A : Module.End ℂ T.U.smooth) {v : T.U.smooth} (m : v ∈ T.localVectors) :
    ((v : T.H),(A v : T.H)) ∈ ((op T A).closure.domRestrict (spanIn T)).graph := by
  have t : ((v : T.H),(A v : T.H)) ∈ (op T A).closure.graph :=
    LinearPMap.le_graph_of_le (op T A).le_closure (op_mem A v)
  obtain ⟨y,r,b⟩ := (op T A).closure.mem_graph_iff.mp t
  have x : (v : T.H) ∈ spanIn T ⊓ (op T A).closure.domain :=
    ⟨span_mem m,LinearPMap.mem_domain_of_mem_graph t⟩
  exact LinearPMap.mem_graph_iff _ |>.mpr
    ⟨⟨v,x⟩,rfl,(LinearPMap.domRestrict_apply (y := y) r.symm).trans b⟩

#print axioms ChargeLift.spanIn
#print axioms ChargeLift.span_mem
#print axioms ChargeLift.span_le
#print axioms ChargeLift.local_graph
end ChargeLift
