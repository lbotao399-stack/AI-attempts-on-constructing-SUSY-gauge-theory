import TargetGenerationSeeds.Forward

/-! Lift every finite word in the image using the original test functions, including repeated labels and the empty word. -/

namespace TargetGenerationSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetBareTransport (words)
open TargetGenerationWords
open scoped SchwartzMap ContDiff
variable {U V : Type} {g : U → V} {D0 : Set Space}
  {B : ℕ → Set U} {f : Test} {u : Word U} {v : Word V}
theorem lift_word {C : Set U} (h : ∀ e ∈ v, e.1 ∈ g '' C) :
    ∃ w : Word U, words g w = v ∧ ∀ e ∈ w, e.1 ∈ C := by
  induction v with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons e v ih =>
    obtain ⟨x,hx,he⟩ := h e List.mem_cons_self
    obtain ⟨w,hw,iw⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    refine ⟨(x,e.2)::w, ?_, ?_⟩
    · change (g x,e.2) :: words g w = e :: v
      rw [he,hw]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hx
      · exact iw t ht

theorem lift_usable (h : usable (image g B) D0 v) :
    ∃ w : Word U, words g w = v ∧ usable B D0 w := by
  have incl : ∀ e ∈ v, e.1 ∈ g '' (⋃ k, B k) := by
    intro e he
    obtain ⟨k,x,hx,hg⟩ := Set.mem_iUnion.mp (h.2 e he)
    exact ⟨x,Set.mem_iUnion.mpr ⟨k,hx⟩,hg⟩
  obtain ⟨w,rfl,hw⟩ := lift_word incl
  exact ⟨w,rfl,(same_safe g).mp h.1,hw⟩

theorem lift_list {L : List (Word V)} (h : ∀ v ∈ L, usable (image g B) D0 v) :
    ∃ R : List (Word U), R.map (words g) = L ∧ ∀ u ∈ R, usable B D0 u := by
  induction L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons v L ih =>
    obtain ⟨w,hw,iw⟩ := lift_usable (h v List.mem_cons_self)
    obtain ⟨R,hR,iR⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    refine ⟨w::R, by rw [List.map_cons,hw,hR], ?_⟩
    simpa only [List.forall_mem_cons] using And.intro iw iR

end
end TargetGenerationSeeds

#print axioms TargetGenerationSeeds.lift_word
#print axioms TargetGenerationSeeds.lift_usable
#print axioms TargetGenerationSeeds.lift_list
