import XuGap.VacatePair

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Emptying the positive chirality sector, one site and color at a time
-/

variable {n : ℕ} [NeZero n]

structure Cleared (S : Finset (PairSlot n)) (V : Ket (Slot n)) : Prop where
  phase : donor n V = 1
  norm : fockForm V V = 1
  minus : ∀ x s, s = 2 ∨ s = 3 → destroy n (atSpin x s) V = 0
  removed : ∀ x ∈ S, ∀ s, s = 0 ∨ s = 1 → destroy n (atSpin x s) V = 0
  remaining : ∀ x ∉ S, ∀ s, s = 0 ∨ s = 1 → create n (atSpin x s) V = 0

theorem start_clear (e : Even n) : Cleared ∅ (reference n) where
  phase := donor_reference e
  norm := reference_unit e
  minus x s h := by
    have a := (reference_filled e).empty (atSpin x s)
    rwa [spin_minus x s h] at a
  removed x h := by simp at h
  remaining x _ s h := by
    have a := (reference_filled e).full (atSpin x s)
    rwa [spin_plus x s h] at a

theorem clear_step {S : Finset (PairSlot n)} {V : Ket (Slot n)} (h : Cleared S V)
    (x : PairSlot n) (hx : x ∉ S) : Cleared (insert x S) (vacate x V) where
  phase := (vacate_donor x V (h.remaining x hx _ (Or.inl rfl))).trans h.phase
  norm := (vacate_norm x V (h.remaining x hx _ (Or.inl rfl))
    (h.remaining x hx _ (Or.inr rfl))).trans h.norm
  minus y s hs := vacate_keep x y V s (h.minus y s hs)
  removed y hy s hs := by
    rcases mem_insert.mp hy with rfl|hy
    · rcases hs with rfl|rfl
      · exact vacate_zero _ _
      · exact vacate_one _ _
    · exact vacate_keep _ _ _ _ (h.removed y hy s hs)
  remaining y hy s hs := by
    rw [mem_insert,not_or] at hy
    exact vacate_away x y V s hy.1 (h.remaining y hy.2 s hs)

theorem clear_exists (e : Even n) (S : Finset (PairSlot n)) : ∃ V, Cleared S V := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,start_clear e⟩
  | insert x S hx ih =>
    obtain ⟨V,h⟩ := ih
    exact ⟨_,clear_step h x hx⟩

#print axioms XuGap.OriginalMeasure.Occupied.start_clear
#print axioms XuGap.OriginalMeasure.Occupied.clear_step
#print axioms XuGap.OriginalMeasure.Occupied.clear_exists

end XuGap.OriginalMeasure.Occupied
