import XuGap.ContactRecursion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A surviving contact expansion has a matching witness

Deleting one pair retains the relative order of every other
occurrence, even for duplicate test rows. A matching alone need
not prevent cancellation in the full expansion.
-/

variable {I : Type} [Fintype I]

inductive Matches (d : Test I → Test I) : List (Test I) → List (Test I) → Prop
  | empty : Matches d [] []
  | keep {l s} (u) : Matches d l s → Matches d (u::l) (u::s)
  | erase {l s} (u) (i : Fin l.length) :
      d u ⬝ᵥ l.get i ≠ 0 → Matches d (l.eraseIdx i.val) s → Matches d (u::l) s

variable {d : Test I → Test I} {P : Bra I}

theorem Matches.sublist {l s : List (Test I)} (h : Matches d l s) : s.Sublist l := by
  induction h with
  | empty => exact .slnil
  | keep u _ ih => exact .cons₂ u ih
  | erase u i _ _ ih => exact .cons u (ih.trans (List.eraseIdx_sublist _ _))

theorem Matches.degree {l s : List (Test I)} (h : Matches d l s) : ∃ k, l.length = s.length + 2*k := by
  induction h with
  | empty => exact ⟨0,rfl⟩
  | keep u _ ih =>
    obtain ⟨k,d⟩ := ih
    exact ⟨k,by simp only [List.length_cons]; omega⟩
  | @erase l s u i _ _ ih =>
    obtain ⟨k,d⟩ := ih
    rw [List.length_eraseIdx,if_pos i.isLt] at d
    have t := i.isLt
    refine ⟨k+1,?_⟩
    rw [List.length_cons]
    omega

theorem Shear.witness (p : Shear P d) (l : List (Test I)) (V : Ket I)
    (h : times P V (letters l) ≠ 0) :
    ∃ s, Matches d l s ∧ V (letters s) ≠ 0 := by
  induction l using WellFounded.induction
      (measure (fun s : List (Test I) => s.length)).wf generalizing V with
  | h l ih =>
    cases l with
    | nil =>
      refine ⟨[],.empty,?_⟩
      change V (sourceAction P 1) ≠ 0 at h
      rwa [p.empty] at h
    | cons u l =>
      rw [p.unfold] at h
      by_cases a : times P (V.comp (LinearMap.mulLeft ℂ (gen u))) (letters l) = 0
      · rw [a,zero_sub,neg_ne_zero] at h
        obtain ⟨i,_,t⟩ := exists_ne_zero_of_sum_ne_zero h
        have b : d u ⬝ᵥ l.get i ≠ 0 := fun e => t (by rw [e,mul_zero,zero_mul])
        have c : times P V (letters (l.eraseIdx i.val)) ≠ 0 := fun e => t (by rw [e,mul_zero])
        have j : (l.eraseIdx i.val).length < (u::l).length :=
          lt_of_le_of_lt (List.length_eraseIdx_le _ _) (Nat.lt_succ_self _)
        obtain ⟨s,m,g⟩ := ih _ j V c
        exact ⟨s,.erase u i b m,g⟩
      · obtain ⟨s,m,g⟩ := ih l (Nat.lt_succ_self _) _ a
        exact ⟨u::s,.keep u m,g⟩

#print axioms XuGap.OriginalMeasure.Occupied.Matches.sublist
#print axioms XuGap.OriginalMeasure.Occupied.Matches.degree
#print axioms XuGap.OriginalMeasure.Occupied.Shear.witness

end XuGap.OriginalMeasure.Occupied
