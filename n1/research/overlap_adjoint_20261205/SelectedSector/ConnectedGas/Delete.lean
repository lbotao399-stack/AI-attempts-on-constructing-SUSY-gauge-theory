import ConnectedGas.Sites

/-! Delete one occurrence incident at the distinguished site. Its entire carrier enters the new root set. No choice of a spanning tree is required. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open PhysicalKeys
variable {I T : Type} [DecidableEq T] {n : ℕ}
    (A : I → Finset T) (S : Finset T) (s : T)

theorem unhit (w : Fin n → I) (hw : anchored A S w) (no : ∀ i, s ∉ A (w i)) :
    anchored A (S.erase s) w := by
  intro i
  obtain ⟨j,e,h⟩ := hw i
  obtain ⟨t,ht,hs⟩ := Finset.not_disjoint_iff.mp h
  refine ⟨j,e,Finset.not_disjoint_iff.mpr ⟨t,ht,Finset.mem_erase.mpr ⟨?_,hs⟩⟩⟩
  exact fun eq => no j (eq ▸ ht)

theorem drop_at (w : Fin (n+1) → I) (hw : anchored A S w)
    (i : Fin (n+1)) (hit : s ∈ A (w i)) :
    anchored A (S.erase s ∪ A (w i)) (w ∘ i.succAbove) := by
  apply (anchored_iff _ _ _).mpr
  intro P start step u
  let Q := fun k => ∀ j, i.succAbove j = k → P j
  have root (k) (h : ¬Disjoint (A (w k)) S) : Q k := by
    intro j eq
    subst k
    obtain ⟨t,ht,hs⟩ := Finset.not_disjoint_iff.mp h
    apply start
    refine Finset.not_disjoint_iff.mpr ⟨t,ht,?_⟩
    by_cases e : t = s
    · subst t
      exact Finset.mem_union_right _ hit
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e,hs⟩)
  have link (k l) (h : ¬Disjoint (A (w k)) (A (w l))) (p : Q k) : Q l := by
    intro j hj
    subst l
    by_cases e : k = i
    · subst k
      obtain ⟨t,ht,hs⟩ := Finset.not_disjoint_iff.mp h
      exact start j (Finset.not_disjoint_iff.mpr ⟨t,hs,Finset.mem_union_right _ ht⟩)
    obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq e
    exact step v j h (p v rfl)
  exact spread A S w hw Q root link _ u rfl

omit [DecidableEq T] in
theorem no_anchor (w : Fin (n+1) → I) : ¬anchored A ∅ w := by
  intro hw
  obtain ⟨_,_,t⟩ := hw 0
  exact t (by simp)

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.unhit
#print axioms XuGap.ConnectedGas.drop_at
#print axioms XuGap.ConnectedGas.no_anchor
