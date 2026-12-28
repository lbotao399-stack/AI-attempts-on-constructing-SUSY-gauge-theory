import XuGap.CommonSign

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The convolution forces one common sign even when the vacuum is zero
-/

variable {J : Type} {P : List J → ℝ} (h : PairRules P)
include h

theorem PairRules.strict (a b s : List J)
    (hn : P (a++s) * P (b++s) < 0)
    (ih : Closer P (a.length + b.length)) :
    convPairs P (a++b) s s < 0 := by
  have t (u v c d : List J) (hu : (u++v).Perm a) (hc : (c++d).Perm b) :
      P (u++c++s) * P (v++d++s) ≤ 0 := by
    apply h.blocked
    · rw [h.perm (hu.append_right s),h.perm (hc.append_right s)]
      exact hn
    · have g := hu.length_eq
      have k := hc.length_eq
      rw [List.length_append] at g k
      rw [← g,← k,← add_assoc] at ih
      exact ih
  rw [convPairs,assign_append]
  apply assign_left_negative
  · intro u v hu
    exact assign_nonpos b _ (fun c d hc => t u v c d hu hc)
  · apply assign_right_negative
    · intro c d hc
      exact t a [] c d (by simp) hc
    · simpa only [List.append_nil,List.nil_append] using hn

theorem PairRules.same_sign (hd : ∀ l a, 0 ≤ convPairs P l a a)
    (a b s : List J) : 0 ≤ P (a++s) * P (b++s) := by
  generalize e : a.length + b.length = n
  induction n using Nat.strong_induction_on generalizing a b s with
  | h n ih =>
    by_contra! hn
    apply (not_lt_of_ge (hd (a++b) s))
    apply h.strict a b s hn
    intro u v t hm
    rw [e] at hm
    exact ih _ hm u v t rfl

theorem PairRules.compare (hn : ∀ l, 0 ≤ convPairs P l [] [])
    (a b : List J) : 0 ≤ P a * P b := by
  simpa only [List.append_nil] using h.same_sign (h.diagonal hn) a b []

#print axioms XuGap.OriginalMeasure.Occupied.PairRules.strict
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.same_sign
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.compare

end XuGap.OriginalMeasure.Occupied
