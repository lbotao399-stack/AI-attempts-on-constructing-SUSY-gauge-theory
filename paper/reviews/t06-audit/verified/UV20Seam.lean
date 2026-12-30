import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Basic

/-! Finite AP seam relocation in one cyclic coordinate. It moves its
location only; it cannot change the holonomy from AP to periodic. -/
namespace UV20Seam

def siteSign {m : ℕ} (c x : Fin m) : ℤ := if c.val < x.val then -1 else 1
def hopSign {m : ℕ} (c x : Fin m) : ℤ := if x.val=c.val then -1 else 1

def next {m : ℕ} (x : Fin m) : Fin m :=
  ⟨(x.val+1)%m, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

theorem relocate {m : ℕ} (c x : Fin m) :
    siteSign c x * hopSign c x * siteSign c (next x) =
      if x.val+1=m then -1 else 1 := by
  change (if c.val<x.val then (-1:ℤ) else 1) *
    (if x.val=c.val then -1 else 1) *
    (if c.val<(x.val+1)%m then -1 else 1) = (if x.val+1=m then -1 else 1)
  by_cases h : x.val+1=m
  · rw [if_pos h,h,Nat.mod_self]
    split_ifs <;> omega
  · have l : x.val+1<m := by omega
    rw [if_neg h,Nat.mod_eq_of_lt l]
    split_ifs <;> omega

theorem sign_square {m : ℕ} (c x : Fin m) : siteSign c x * siteSign c x = 1 := by
  unfold siteSign
  split_ifs <;> omega

theorem twelve_component_det_factor {m : ℕ} (c x : Fin m) : siteSign c x ^ 12 = 1 := by
  unfold siteSign
  split_ifs <;> decide

#print axioms relocate
#print axioms twelve_component_det_factor
end UV20Seam
