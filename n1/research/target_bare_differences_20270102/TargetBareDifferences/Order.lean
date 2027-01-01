import TargetReconstruction.Bounds.Compose

/-! A variable slot between two ordered words. Both the label and the test may vary. -/

namespace TargetBareDifferences
noncomputable section
open Paper TargetReconstruction Filter Topology
open TargetReconstruction.Bounds (word InSpace)
open scoped SchwartzMap
variable {V : Type}

theorem cons_words {k : ℕ} (a : V × Test) (v : Fin k → V) (g : Fin k → Test) :
    word (Fin.cons a.1 v) (Fin.cons a.2 g) = a :: word v g := by
  unfold Bounds.word
  rw [← List.ofFn_cons]
  congr 1
  funext j
  cases j using Fin.cases <;> simp

theorem ordered [Zero V] (u w : Word V) :
    ∃ (k : ℕ) (i : Fin k) (v : Fin k → V) (g : Fin k → Test), ∀ (x : V) (f : Test),
      word (Function.update v i x) (Function.update g i f) = u ++ (x,f) :: w := by
  let z := (0 : V)
  induction u with
    | nil =>
      refine ⟨w.length+1,0, Fin.cons z (fun j => (w.get j).1),
        Fin.cons 0 (fun j => (w.get j).2),?_⟩
      intro x f
      rw [Fin.update_cons_zero,Fin.update_cons_zero]
      exact (cons_words (x,f) _ _).trans (congrArg (List.cons (x,f)) (Bounds.word_get w))
    | cons e u ih =>
      obtain ⟨k,i,v,g,eq⟩ := ih
      refine ⟨k+1,i.succ,Fin.cons e.1 v,Fin.cons e.2 g,?_⟩
      intro x f
      rw [← Fin.cons_update,← Fin.cons_update,cons_words,eq,List.cons_append]

theorem disjoint_supports {k : ℕ} {u : Fin k → V} {g : Fin k → Test}
    (h : Disjoined (word u g)) : InSpace k (fun j => tsupport (g j)) := by
  constructor
  · exact fun j => h.1 _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  · have pair := List.pairwise_ofFn.mp h.2
    exact pair

end
end TargetBareDifferences

#print axioms TargetBareDifferences.cons_words
#print axioms TargetBareDifferences.ordered
#print axioms TargetBareDifferences.disjoint_supports
