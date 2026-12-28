import XuGap.PairAssignments

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A duplicated label forces one whole pair in each copy
-/

variable {J : Type}

def convPairs (P : List J → ℝ) (l a b : List J) : ℝ :=
  assign l (fun s t => P (s++a) * P (t++b))

structure PairRules (P : List J → ℝ) : Prop where
  perm : ∀ {a b : List J}, a.Perm b → P a = P b
  twice : ∀ x a, P (x::x::a) = 0

variable {P : List J → ℝ} (h : PairRules P)
include h

theorem PairRules.push (x : J) (l a : List J) :
    P (l ++ x::a) = P (x::(l++a)) := h.perm List.perm_middle

theorem PairRules.split (x : J) (l a b : List J) :
    convPairs P (x::l) a b = convPairs P l (x::a) b + convPairs P l a (x::b) := by
  simp only [convPairs,assign_cons,List.cons_append,h.push]

theorem PairRules.kill (x : J) (l a : List J) : P (l ++ x::x::a) = 0 := by
  rw [h.push,h.perm (List.perm_middle.cons x),h.twice]

theorem PairRules.duplicate (x : J) (l a : List J) :
    convPairs P (x::x::l) a a = 2 * convPairs P l (x::a) (x::a) := by
  rw [h.split,h.split,h.split,two_mul]
  simp only [convPairs,h.kill,zero_mul,mul_zero,assign_zero,zero_add,add_zero]

theorem PairRules.diagonal (hn : ∀ l, 0 ≤ convPairs P l [] []) (l a : List J) :
    0 ≤ convPairs P l a a := by
  induction a generalizing l with
  | nil => exact hn l
  | cons x a ih =>
    have p := ih (x::x::l)
    rw [h.duplicate] at p
    exact nonneg_of_mul_nonneg_right p (by norm_num)

#print axioms XuGap.OriginalMeasure.Occupied.PairRules.push
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.split
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.kill
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.duplicate
#print axioms XuGap.OriginalMeasure.Occupied.PairRules.diagonal

end XuGap.OriginalMeasure.Occupied
