import Endpoint.Last
import Endpoint.Order

/-! Subtract exactly one terminal scalar in a word of arbitrary length. Crossed matches remain present. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α σ : Type} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b b' : α × σ → α × σ → ℂ} {C : α × σ → F → F}
  {Y Z : List (α × σ) → F} {q : α × σ}

theorem same_row (h : b' q = b q) (l : List (α × σ)) :
    cross b' q l Y = cross b q l Y := by
  induction l generalizing Y with
  | nil => rfl
  | cons i l ih => rw [cross,cross,h,ih]

theorem difference_short {l : List (α × σ)} (h : l.length < 2) :
    differenceEdge b b' l = 0 := by
  rcases l with _ | ⟨i, _ | ⟨j,l⟩⟩
  · rfl
  · rfl
  simp at h
  omega

theorem splice (a : expands b C Y) (c : expands b' C Z) (e : Z [] = Y [])
    (lin : ∀ i x y (s : ℂ), C i (x - s • y) = C i x - s • C i y)
    (n : ℕ) (l s : List (α × σ)) (hl : l.length = n) (hs : s.length ≤ 2)
    (he : ∀ i ∈ l, b' i = b i) :
    Z (l ++ s) = Y (l ++ s) - differenceEdge b b' s • Y l := by
  induction n using Nat.strong_induction_on generalizing s l with
  | h n ih =>
    cases l with
    | nil => exact mutual_base a c e s hs
    | cons q l =>
      have hn : l.length < n := by simp at hl; omega
      have hd (i) (h : i ∈ l) := he i (List.mem_cons_of_mem q h)
      have hc : ∀ t : List (α × σ), t.length < s.length → Z (l ++ t) = Y (l ++ t) := by
        intro t ht
        simpa only [difference_short (show t.length < 2 by omega),zero_smul,sub_zero] using
          ih _ hn l t rfl (by omega) hd
      have h : ∀ u i v, l = u ++ i::v → Z ((u ++ v) ++ s) =
          Y ((u ++ v) ++ s) - differenceEdge b b' s • Y (u ++ v) := by
        intro u i v t
        subst l
        refine ih _ ?_ _ s rfl hs (remove_facts u i v hd)
        simp only [List.length_append,List.length_cons] at hn ⊢
        omega
      rw [List.cons_append,c,same_row (he q (List.mem_cons_self ..)),a q (l ++ s),a q l,ih _ hn _ s rfl hs hd,
        lin,cross_step l s hs _ h hc,smul_add]
      abel

#print axioms Endpoint.same_row
#print axioms Endpoint.difference_short
#print axioms Endpoint.splice

end Endpoint
end
