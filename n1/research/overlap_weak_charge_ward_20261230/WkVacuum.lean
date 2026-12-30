import WkGraph
import WkOrdered

/-!
# Weighted graph convergence on all local vectors is equivalent to its vacuum test
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

theorem graph_word (c : VacuumBalance.Core T) {D : ℕ → Module.End ℂ T.U.smooth}
    (a : StableAction T D) (z : ℕ → ℂ) (e : GraphNull T (fun n => z n • D n T.Ω))
    (l : List (T.L × Test)) (k : ∀ p ∈ l, HasCompactSupport p.2) :
    GraphNull T (fun n => z n • D n ((l.map fun p => T.field p.1 p.2).prod T.Ω)) := by
  induction l with
  | nil => exact e
  | cons p l ih =>
    have v := graph_field c (T.par p.1) p.2 (ih (fun q m => k _ (List.mem_cons_of_mem _ m)))
    intro i
    refine (v i).congr' ?_
    filter_upwards [a p.1 p.2 (k p (List.mem_cons_self ..))] with n hn
    rw [map_smul, List.map_cons, List.prod_cons,Module.End.mul_apply]
    rw [← Module.End.mul_apply, ← hn,Module.End.mul_apply]

theorem vacuum : VacuumCriterion := by
  intro T c D a z
  constructor
  · intro e v hv
    unfold Theory.localVectors at hv
    induction hv using Submodule.span_induction with
    | mem u h =>
      obtain ⟨l,k,rfl⟩ := h
      exact graph_word c a z e l k
    | zero =>
      intro i
      simp
    | add x y _ _ r s =>
      simp only [map_add,smul_add]
      exact graph_add r s
    | smul b x _ r =>
      simp only [map_smul,smul_comm (z _) b]
      exact graph_scale r b
  · intro i
    exact i T.Ω (Submodule.subset_span ⟨[],by simp,rfl⟩)

#print axioms WeakWard.graph_word
#print axioms WeakWard.vacuum
end WeakWard
