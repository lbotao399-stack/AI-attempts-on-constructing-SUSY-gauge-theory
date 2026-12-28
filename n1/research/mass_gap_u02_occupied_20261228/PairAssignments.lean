import XuGap.SourceBracket

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Binary assignments of an ordered list

Every occurrence is assigned independently. Even equal entries are
distinct decisions and both sublists retain their original order.
-/

variable {J : Type}

def assign : List J → (List J → List J → ℝ) → ℝ
  | [], F => F [] []
  | x::l, F => assign l (fun a b => F (x::a) b) + assign l (fun a b => F a (x::b))

theorem assign_nil (F : List J → List J → ℝ) : assign [] F = F [] [] := rfl

theorem assign_cons (x : J) (l : List J) (F : List J → List J → ℝ) :
    assign (x::l) F = assign l (fun a b => F (x::a) b) +
      assign l (fun a b => F a (x::b)) := rfl

theorem assign_append (s t : List J) (F : List J → List J → ℝ) :
    assign (s++t) F =
      assign s (fun a b => assign t (fun c d => F (a++c) (b++d))) := by
  induction s generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [List.cons_append,assign_cons,assign_cons,ih,ih]
    rfl

theorem assign_zero (l : List J) : assign l (fun _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [assign_cons,ih,zero_add]

theorem assign_nonpos (l : List J) (F : List J → List J → ℝ)
    (h : ∀ a b, (a++b).Perm l → F a b ≤ 0) : assign l F ≤ 0 := by
  induction l generalizing F with
  | nil => exact h [] [] (.refl _)
  | cons x l ih =>
    rw [assign_cons]
    exact add_nonpos (ih _ fun a b p => h _ _ (p.cons x))
      (ih _ fun a b p => h _ _ (List.perm_middle.trans (p.cons x)))

theorem assign_left_negative (l : List J) (F : List J → List J → ℝ)
    (h : ∀ a b, (a++b).Perm l → F a b ≤ 0) (hn : F l [] < 0) : assign l F < 0 := by
  induction l generalizing F with
  | nil => exact hn
  | cons x l ih =>
    rw [assign_cons]
    exact add_neg_of_neg_of_nonpos (ih _ (fun a b p => h _ _ (p.cons x)) hn)
      (assign_nonpos l _ fun a b p => h _ _ (List.perm_middle.trans (p.cons x)))

theorem assign_right_negative (l : List J) (F : List J → List J → ℝ)
    (h : ∀ a b, (a++b).Perm l → F a b ≤ 0) (hn : F [] l < 0) : assign l F < 0 := by
  induction l generalizing F with
  | nil => exact hn
  | cons x l ih =>
    rw [assign_cons]
    exact add_neg_of_nonpos_of_neg (assign_nonpos l _ fun a b p => h _ _ (p.cons x))
      (ih _ (fun a b p => h _ _ (List.perm_middle.trans (p.cons x))) hn)

#print axioms XuGap.OriginalMeasure.Occupied.assign_nil
#print axioms XuGap.OriginalMeasure.Occupied.assign_cons
#print axioms XuGap.OriginalMeasure.Occupied.assign_append
#print axioms XuGap.OriginalMeasure.Occupied.assign_zero
#print axioms XuGap.OriginalMeasure.Occupied.assign_nonpos
#print axioms XuGap.OriginalMeasure.Occupied.assign_left_negative
#print axioms XuGap.OriginalMeasure.Occupied.assign_right_negative

end XuGap.OriginalMeasure.Occupied
