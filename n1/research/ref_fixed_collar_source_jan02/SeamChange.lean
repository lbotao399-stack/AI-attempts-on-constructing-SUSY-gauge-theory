import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic

/-- Antiperiodic seam at the last positive link and at the antipode differ by
an exact site sign. This formulation uses canonical residue representatives.
The cases where the two seams coincide are included. -/
def siteSign (n x : ℕ) : ℤ := if n/2 < x then -1 else 1
def nativeSeam (n x : ℕ) : ℤ := if x+1=n then -1 else 1
def targetSeam (n x : ℕ) : ℤ := if x=n/2 then -1 else 1

theorem seam_coboundary (n x : ℕ) (hn : 1 < n) (hx : x<n) :
    targetSeam n x = siteSign n x * nativeSeam n x * siteSign n ((x+1)%n) := by
  by_cases hlast : x+1=n
  · rw [hlast, Nat.mod_self]
    unfold targetSeam siteSign nativeSeam
    split_ifs <;> first | decide | omega
  · have hlt : x+1<n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    unfold targetSeam siteSign nativeSeam
    split_ifs <;> first | decide | omega

theorem siteSign_sq (n x : ℕ) : siteSign n x * siteSign n x = 1 := by
  unfold siteSign; split <;> decide

#print axioms seam_coboundary
#print axioms siteSign_sq

-- ZMod identity and complete four-dimensional product.
open scoped BigOperators

theorem seam_zmod (n : ℕ) [NeZero n] (hn : 1<n) (x : ZMod n) :
    (if x=((n/2:ℕ):ZMod n) then (-1:ℤ) else 1) =
      siteSign n x.val * (if x=(-1:ZMod n) then (-1:ℤ) else 1) *
        siteSign n (x+1).val := by
  have hx := ZMod.val_lt x
  have ht : x=((n/2:ℕ):ZMod n) ↔ x.val=n/2 := by
    rw [← (ZMod.val_injective n).eq_iff, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hneg : (-1 : ZMod n).val = n-1 := by
    cases n with
    | zero => omega
    | succ n => exact ZMod.val_neg_one n
  have hlast : x=(-1:ZMod n) ↔ x.val+1=n := by
    rw [← (ZMod.val_injective n).eq_iff,hneg]
    omega
  have hstep : (x+1).val=(x.val+1)%n := by
    rw [ZMod.val_add]
    congr
    rw [← Nat.cast_one (R:=ZMod n), ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  rw [if_congr ht rfl rfl, if_congr hlast rfl rfl,hstep]
  exact seam_coboundary n x.val hn hx

#print axioms seam_zmod

