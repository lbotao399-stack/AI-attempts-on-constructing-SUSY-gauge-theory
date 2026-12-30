import QlDomain

/-!
# Testing the Hilbert adjoint on the graph of a densely defined operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adj_graph (F : LinearPMap ℂ H H) (d : Dense (F.domain : Set H)) (p : H × H) :
    p ∈ F.adjoint.graph ↔ ∀ q ∈ F.graph, ⟪p.2,q.1⟫_ℂ = ⟪p.1,q.2⟫_ℂ := by
  constructor
  · intro k q m
    obtain ⟨y,rfl⟩ := F.adjoint.mem_graph_iff'.mp k
    obtain ⟨x,rfl⟩ := F.mem_graph_iff'.mp m
    change ⟪F.adjoint y,(x : H)⟫_ℂ = ⟪(y : H),F x⟫_ℂ
    rw [LinearPMap.adjoint_apply_of_dense d]
    exact LinearPMap.adjointAux_inner d y x
  · intro k
    have e : ∀ x : F.domain, ⟪p.2,(x : H)⟫_ℂ = ⟪p.1,F x⟫_ℂ := fun x => k _ (F.mem_graph x)
    have m : p.1 ∈ F.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists _ ⟨_,e⟩
    exact F.adjoint.mem_graph_iff.mpr ⟨⟨p.1,m⟩,rfl,LinearPMap.adjoint_apply_eq d _ e⟩

theorem adj_closure (F : LinearPMap ℂ H H) (d : Dense (F.domain : Set H)) (k : F.IsClosable) :
    F.closure.adjoint = F.adjoint := by
  have b : Dense (F.closure.domain : Set H) :=
    d.mono (LinearPMap.domain_mono.monotone F.le_closure)
  apply LinearPMap.eq_of_eq_graph
  apply SetLike.ext
  intro p
  rw [adj_graph _ b,adj_graph _ d,← k.graph_closure_eq_closure_graph]
  refine ⟨fun e q m => e q (F.graph.le_topologicalClosure m),?_⟩
  intro e q m
  let u := fun z : H × H => ⟪p.2,z.1⟫_ℂ
  let v := fun z : H × H => ⟪p.1,z.2⟫_ℂ
  have c : IsClosed {z | u z = v z} :=
    isClosed_eq (by unfold u; fun_prop) (by unfold v; fun_prop)
  exact closure_minimal (s := (F.graph : Set (H × H))) (fun z a => e z a) c m

#print axioms ChargeLift.adj_graph
#print axioms ChargeLift.adj_closure
end ChargeLift
