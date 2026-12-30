import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A cheapest finite subset including multiplicities

There is no global choice of an order on equal singular values.
-/

noncomputable section
open Finset
namespace XuGap.WardDefect

variable {I : Type*} [DecidableEq I] (f : I → ℝ)

theorem cheapest (s : Finset I) (q : ℕ) (hq : q ≤ s.card) :
    ∃ u ⊆ s, u.card = q ∧ ∀ i ∈ u, ∀ j ∈ s, j ∉ u → f i ≤ f j := by
  induction q generalizing s with
  | zero => exact ⟨∅,empty_subset s,card_empty,by simp⟩
  | succ q ih =>
    obtain ⟨x,hx,hmin⟩ := exists_min_image s f (card_pos.mp (by omega))
    obtain ⟨u,hu,hc,hl⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx]; omega)
    have hnu : x ∉ u := fun h => (mem_erase.mp (hu h)).1 rfl
    refine ⟨insert x u,insert_subset_iff.mpr ⟨hx,hu.trans (erase_subset _ _)⟩,
      by rw [card_insert_of_not_mem hnu,hc],?_⟩
    intro i hi j hj hn
    rcases mem_insert.mp hi with rfl|hi
    · exact hmin j hj
    · have hne : j ≠ x := fun e => hn (mem_insert.mpr (.inl e))
      exact hl i hi j (mem_erase.mpr ⟨hne,hj⟩) (fun h => hn (mem_insert.mpr (.inr h)))

variable [Fintype I]

def below (b : ℝ) := univ.filter (fun i => f i < b)

omit [DecidableEq I] in
theorem mem_below (b : ℝ) (i : I) : i ∈ below f b ↔ f i < b := by
  simp [below]

theorem place {b l : ℝ} (hl : ∀ i, l ≤ f i) {q : ℕ} (h : q < (below f b).card) :
    ∃ u : Finset I, u.card = q ∧ ∃ t : ℝ, l ≤ t ∧ t < b ∧
      (∀ i ∈ u, f i ≤ t) ∧ ∀ j ∈ uᶜ, t ≤ f j := by
  obtain ⟨u,hu,hc,hmin⟩ := cheapest f (below f b) q h.le
  have hs : ((below f b) \ u).Nonempty := by
    by_contra hn
    have hr : below f b ⊆ u := by
      intro i hi
      by_contra hf
      exact hn ⟨i,mem_sdiff.mpr ⟨hi,hf⟩⟩
    exact (not_le.mpr h) ((card_le_card hr).trans_eq hc)
  obtain ⟨x,hx,hx'⟩ := exists_min_image _ f hs
  obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
  have hb := (mem_below f b x).mp hx₁
  refine ⟨u,hc,f x,hl x,hb,fun i hi => hmin i hi x hx₁ hx₂,?_⟩
  intro j hj
  by_cases hjb : f j < b
  · exact hx' j (mem_sdiff.mpr ⟨(mem_below f b j).mpr hjb,mem_compl.mp hj⟩)
  · exact hb.le.trans (le_of_not_gt hjb)

#print axioms XuGap.WardDefect.cheapest
#print axioms XuGap.WardDefect.below
#print axioms XuGap.WardDefect.mem_below
#print axioms XuGap.WardDefect.place

end XuGap.WardDefect
