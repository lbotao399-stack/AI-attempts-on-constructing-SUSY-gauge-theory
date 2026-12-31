import ChargeLimit.OperatorGenerator

/-! A weak test for the entire closed graph on a dense
set of words. Products of graphs can be used in the forward
direction on any domain where both operations make sense. -/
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

def Linked (C : Carrier G) (A : Module.End ℂ D) (u v : C.H) :=
  (u,v) ∈ (C.op A).graph.topologicalClosure

lemma Linked.plus (h : Linked C A u v) (g : Linked C A w z) :
    Linked C A (u+w) (v+z) := (C.op A).graph.topologicalClosure.add_mem h g

lemma Linked.scale (h : Linked C A u v) (c : ℂ) :
    Linked C A (c • u) (c • v) := (C.op A).graph.topologicalClosure.smul_mem c h

lemma Linked.minus (h : Linked C A u v) (g : Linked C A w z) :
    Linked C A (u-w) (v-z) := (C.op A).graph.topologicalClosure.sub_mem h g

namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
include b p

theorem linked_iff (a : Expression q A B) :
    Linked C A u v ↔ ∀ x, ⟪C.eval (B x),u⟫_ℂ = ⟪C.eval x,v⟫_ℂ := by
  refine ⟨fun h x => ?_,(a.paired b p).graph b.shifts C (a.regular b p)⟩
  have he := ChargeLimit.Flow.formal_on_closure ((a.paired b p).adjoint b.shifts C)
    h (C.vector x)
  rwa [(a.swap.paired b p).field b.shifts C,C.vector_val] at he

lemma linked_unique (a : Expression q A B) (g : Linked C A u v)
    (h : Linked C A u w) : v = w :=
  C.words.total.eq_of_inner_right ℂ (fun x =>
    ((a.linked_iff b p).mp g x).symm.trans ((a.linked_iff b p).mp h x))

lemma linked_word (a : Expression q A B) (C : Carrier G) (x : D) :
    Linked C A (C.eval x) (C.eval (A x)) := by
  rw [← (a.paired b p).field b.shifts C x]
  exact (C.op A).graph.le_topologicalClosure ((C.op A).mem_graph (C.vector x))

lemma linked_add (a : Expression q A B) (c : Expression q T U)
    (h : Linked C A u v) (g : Linked C T u w) : Linked C (A+T) u (v+w) := by
  rw [(a.add c).linked_iff b p]
  intro x
  rw [LinearMap.add_apply,map_add,inner_add_left,inner_add_right,
    (a.linked_iff b p).mp h,(c.linked_iff b p).mp g]

lemma linked_smul (a : Expression q A B) (h : Linked C A u v) (c : ℂ) :
    Linked C (c • A) u (c • v) := by
  rw [(a.smul c).linked_iff b p]
  intro x
  rw [LinearMap.smul_apply,map_smul,inner_smul_left,← star_def,star_star,
    inner_smul_right,(a.linked_iff b p).mp h]

theorem linked_mul (a : Expression q A B) (c : Expression q T U)
    (h : Linked C A v w) (g : Linked C T u v) : Linked C (A*T) u w := by
  rw [(a.mul c).linked_iff b p]
  intro x
  rw [Module.End.mul_apply,(c.linked_iff b p).mp g,(a.linked_iff b p).mp h]

end Gaps.Expression
end ChargeLimit.Heat
