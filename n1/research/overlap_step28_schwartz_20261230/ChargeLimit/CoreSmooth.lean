import ChargeLimit.CoreGraph

/-! A vector and all its successive images under the closed
time generator. No invariance of the finite words under real
time evolution is needed. -/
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

namespace Carrier
variable (C : Carrier G)

def smooth (T : Module.End ℂ D) : Submodule ℂ C.H where
  carrier := {u | ∃ f : ℕ → C.H, f 0 = u ∧ ∀ n, Linked C T (f n) (f (n+1))}
  zero_mem' := ⟨fun _ => 0,rfl,fun _ => (C.op T).graph.topologicalClosure.zero_mem⟩
  add_mem' := by
    rintro u v ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨fun n => f n + g n,rfl,fun n => (hf n).plus (hg n)⟩
  smul_mem' := by
    rintro c u ⟨f,rfl,hf⟩
    exact ⟨fun n => c • f n,rfl,fun n => (hf n).scale c⟩

lemma smooth_step {C : Carrier G} {u : C.H} (h : u ∈ C.smooth T) :
    ∃ v ∈ C.smooth T, Linked C T u v := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f 1,⟨fun n => f (n+1),rfl,fun n => hf (n+1)⟩,hf 0⟩

end Carrier

namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
include b p

lemma word_smooth (a : Expression q A B) (C : Carrier G) (x : D) :
    C.eval x ∈ C.smooth A := by
  refine ⟨fun n => C.eval (A^[n] x),rfl,fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact a.linked_word b p C _

lemma domain_le (a : Expression q A B) (C : Carrier G) : C.domain ≤ C.smooth A := by
  rintro _ ⟨x,rfl⟩
  exact a.word_smooth b p C x

lemma smooth_dense (a : Expression q A B) (C : Carrier G) :
    Dense (C.smooth A : Set C.H) := C.total.mono (a.domain_le b p C)

end Gaps.Expression
end ChargeLimit.Heat
