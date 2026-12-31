import ChargeLimit.CorePolynomial

/-! Enlarging from word classes to smooth vectors changes
neither the graph closures nor the paired adjoints. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
variable (a : Expression q A B) (c : Expression q T U)

def operatorOn (C : Carrier G) :=
  operator ((C.smooth (q.lower 3)).subtype.comp (a.act b p C))

theorem extends_word (C : Carrier G) : C.op A ≤ a.operatorOn b p C := by
  apply LinearPMap.le_of_le_graph
  intro z hz
  obtain ⟨x,rfl⟩ := (C.op A).mem_graph_iff'.mp hz
  let y : C.smooth (q.lower 3) := ⟨x,(lower b.built 3).domain_le b p C x.property⟩
  have he : C.op A x = a.operatorOn b p C y :=
    a.linked_unique b p ((C.op A).graph.le_topologicalClosure ((C.op A).mem_graph x))
      (a.value b p y)
  rw [he]
  exact (a.operatorOn b p C).mem_graph y

theorem within_closure (C : Carrier G) :
    a.operatorOn b p C ≤ (C.op A).closure := by
  apply LinearPMap.le_of_le_graph
  rw [← ((a.paired b p).closable b.shifts C).graph_closure_eq_closure_graph]
  intro z hz
  obtain ⟨x,rfl⟩ := (a.operatorOn b p C).mem_graph_iff'.mp hz
  exact a.value b p x

theorem same_closure (C : Carrier G) :
    (a.operatorOn b p C).closure = (C.op A).closure := by
  have hc := (a.paired b p).closable b.shifts C
  have hx := hc.closure_isClosed.isClosable.leIsClosable (a.within_closure b p C)
  apply LinearPMap.eq_of_eq_graph
  rw [← hx.graph_closure_eq_closure_graph]
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _
      (LinearPMap.le_graph_of_le (a.within_closure b p C)) hc.closure_isClosed
  · rw [← hc.graph_closure_eq_closure_graph]
    exact Submodule.topologicalClosure_minimal _
      ((LinearPMap.le_graph_of_le (a.extends_word b p C)).trans
        (a.operatorOn b p C).graph.le_topologicalClosure)
      (a.operatorOn b p C).graph.isClosed_topologicalClosure

theorem formal (u v : C.smooth (q.lower 3)) :
    ⟪(a.swap.act b p C u : C.H),(v:C.H)⟫_ℂ = ⟪(u:C.H),(a.act b p C v : C.H)⟫_ℂ := by
  have hh : (v.1,(a.act b p C v:C.H)) ∈ (C.op B).adjoint.graph := by
    rw [← a.maximal b p C,← ((a.paired b p).closable b.shifts C).graph_closure_eq_closure_graph]
    exact a.value b p v
  rw [← adjoint_closure _ C.total ((a.swap.paired b p).closable b.shifts C),
    LinearPMap.adjoint_graph_eq_graph_adjoint (C.total.mono (C.op B).le_closure.1),
    Submodule.mem_adjoint_iff] at hh
  apply sub_eq_zero.mp
  apply hh
  rw [← ((a.swap.paired b p).closable b.shifts C).graph_closure_eq_closure_graph]
  exact a.swap.value b p u

end Gaps.Expression
end ChargeLimit.Heat
