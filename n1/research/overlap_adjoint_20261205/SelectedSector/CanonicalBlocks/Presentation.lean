import CanonicalBlocks.PhysicalRead

/-! The physical carrier list is common to every branch. Its slots partition the actual numbered word in order. Every key has its old site in the corresponding carrier. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths
variable {F T : Type} [DecidableEq F] (x : Raw F T)

variable [DecidableEq T] {N : ℕ} (e : Fin N ≃ ActualSlots F)
    (X : ActualSlots F → T) (i : x.index)

def Raw.presentation (f : Fin x.fixed.length → List (Fin (x.kept i).length)) : Prop :=
  (List.finRange x.fixed.length).flatMap f = List.finRange (x.kept i).length ∧
    (∀ k, Even (f k).length) ∧
      ∀ k r, r ∈ f k → X (e (x.numbered e i r)) ∈ x.fixed.get k

variable (site : F → T) (hx : x.valid site)
    (hi : located X x.incoming) (link : ∀ t, X (inject F t) = site t.1)

include hx hi link in
theorem Raw.present :
    ∃ f, x.presentation e X i f := by
  obtain ⟨v,read,regions,loc⟩ := x.regions site hx X hi link i
  obtain ⟨order,parity,hit⟩ := footprint_slots X v loc (x.key i) read
  let f := fun k : Fin v.length => slots (x.key i) (v.get k).1
  have lift (s : List (Finset T)) (hs : v.map Prod.snd = s) :
      ∃ g : Fin s.length → List (Fin (x.kept i).length),
        (List.finRange s.length).flatMap g = List.finRange (x.kept i).length ∧
          (∀ k, Even (g k).length) ∧
          ∀ k r, r ∈ g k → X (e (x.numbered e i r)) ∈ s.get k := by
    subst s
    have ren {m n : ℕ} (eq : m = n) :
        (List.finRange m).map (Fin.cast eq) = List.finRange n := by
      subst n
      exact List.map_id _
    let re := Fin.cast (List.length_map (f := Prod.snd) (as := v))
    refine ⟨fun k => f (re k),?_,fun k => parity (re k),?_⟩
    · rw [← List.flatMap_map,ren]
      exact order
    · intro k r hr
      have label : e (x.numbered e i r) = x.key i r := target e (x.key i) r
      rw [label,List.get_eq_getElem,List.getElem_map]
      exact hit (re k) r hr
  exact lift _ regions

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.presentation
#print axioms XuGap.CanonicalBlocks.Raw.present
