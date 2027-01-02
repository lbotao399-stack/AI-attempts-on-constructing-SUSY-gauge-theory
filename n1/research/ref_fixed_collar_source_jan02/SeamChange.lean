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

/-- Product of site signs: all unchanged coordinates cancel exactly. -/
def multiSign {d n : ℕ} (x : Fin d → ZMod n) : ℤ :=
  ∏ j, siteSign n (x j).val

theorem multiSign_sq {d n : ℕ} (x : Fin d → ZMod n) :
    multiSign x * multiSign x = 1 := by
  unfold multiSign
  rw [←Finset.prod_mul_distrib]
  simp only [siteSign_sq,Finset.prod_const_one]

theorem multiSign_seam {d n : ℕ} [NeZero n] (hn : 1<n)
    (x y : Fin d → ZMod n) (i : Fin d)
    (hi : y i = x i+1) (hj : ∀ j, j≠i → y j=x j) :
    (if x i=((n/2:ℕ):ZMod n) then (-1:ℤ) else 1) =
      multiSign x * (if x i=(-1:ZMod n) then (-1:ℤ) else 1) * multiSign y := by
  have hp : ∏ j ∈ Finset.univ.erase i, siteSign n (y j).val =
      ∏ j ∈ Finset.univ.erase i, siteSign n (x j).val := by
    apply Finset.prod_congr rfl
    intro j h
    rw [hj j (Finset.mem_erase.mp h).1]
  have hsq : (∏ j ∈ Finset.univ.erase i, siteSign n (x j).val) *
      (∏ j ∈ Finset.univ.erase i, siteSign n (x j).val)=1 := by
    rw [←Finset.prod_mul_distrib]
    simp only [siteSign_sq,Finset.prod_const_one]
  unfold multiSign
  rw [←Finset.mul_prod_erase _ (fun j=>siteSign n (x j).val) (Finset.mem_univ i),
      ←Finset.mul_prod_erase _ (fun j=>siteSign n (y j).val) (Finset.mem_univ i), hp]
  -- Isolate the identical factors on the unchanged axes.
  rw [seam_zmod n hn (x i),hi]
  calc
    _ = (siteSign n (x i).val *
      (if x i=(-1:ZMod n) then (-1:ℤ) else 1) *
      siteSign n (x i+1).val) *
      ((∏ j ∈ Finset.univ.erase i, siteSign n (x j).val) *
        (∏ j ∈ Finset.univ.erase i, siteSign n (x j).val)) := by rw [hsq,mul_one]
    _ = _ := by ac_rfl

#print axioms multiSign_sq
#print axioms multiSign_seam
