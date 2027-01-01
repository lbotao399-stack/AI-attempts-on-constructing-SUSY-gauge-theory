import TargetWindowComparison.Chart

/-! Reverse the first half of a list of insertions, retaining the original index order on each copy. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {α : Type}

def join (a b : Fin m → α) : Fin (m+m) → α := Fin.append (fun i => a i.rev) b

def head (u : Fin (m+m) → α) (i : Fin m) : α := u (i.rev.castAdd m)
def tail (u : Fin (m+m) → α) (i : Fin m) : α := u (i.natAdd m)

theorem head_join (a b : Fin m → α) : head (join a b) = a := by
  funext i
  rw [head,join,Fin.append_left,Fin.rev_rev]

theorem tail_join (a b : Fin m → α) : tail (join a b) = b := by
  funext i
  rw [tail,join,Fin.append_right]

theorem join_head_tail (x : Fin (m+m) → α) : join (head x) (tail x) = x := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro i
    rw [join,Fin.append_left,head,Fin.rev_rev]
  · intro i
    rw [join,Fin.append_right,tail]

theorem join_list (a b : Fin m → α) :
    List.ofFn (join a b) = (List.ofFn a).reverse ++ List.ofFn b := by
  rw [List.ofFn_add]
  congr 1
  · refine List.ext_getElem (by simp) ?_
    intro i hi hj
    rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
    change Fin.append (fun j => a j.rev) b ((⟨i,by simpa using hi⟩ : Fin m).castAdd m) = _
    rw [Fin.append_left]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev,List.length_ofFn]
    omega
  · congr 1
    funext i
    exact Fin.append_right _ _ _

omit [AddCommGroup V] [Module ℂ V] in
theorem join_word (a b : Fin m → V) (f g : Fin m → Test) :
    word (join a b) (join f g) = (word a f).reverse ++ word b g := by
  unfold word
  rw [← join_list]
  congr 1
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro i; simp only [join,Fin.append_left]
  · intro i; simp only [join,Fin.append_right]

end
end TargetReconstruction.ShortTest
