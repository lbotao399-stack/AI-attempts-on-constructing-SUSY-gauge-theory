import XuGap.ExteriorGaussian
import XuGap.CrossedEvaluation
import LatticeGap.Fields

/-!
# Two and four insertions of actual slots

Here the skew matrix may be any invertible matrix in the U01 slot
order. All coefficients include the oriented vacuum. We put each
new row on the right, as required by gaussian_contact.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

def letters : Obs n →ₐ[ℂ] Bra (Slot n) :=
  FreeAlgebra.lift ℂ fun i => gen (unitRow i)

def slot (i : Slot n) := gen (unitRow i)

theorem read_slot (i : Slot n) : letters (FreeAlgebra.ι ℂ i) = slot i := by
  rw [letters,FreeAlgebra.lift_ι_apply]
  rfl

theorem slot_skew (i j : Slot n) : slot j * slot i = -(slot i * slot j) :=
  eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (unitRow j) (unitRow i))

variable {M K : Op n}

theorem skew_ordered (s : Mᵀ = -M) : Skew (orderedMatrix M) := by
  intro i j
  exact congrFun (congrFun s ((slotOrder n).symm i)) ((slotOrder n).symm j)

theorem row_cancel (e : K * M = 1) (j : Slot n) : K j ᵥ* M = unitRow j := by
  have t := Matrix.vecMul_vecMul (unitRow j) K M
  rw [e,Matrix.vecMul_one,unitRow,Matrix.single_vecMul,one_smul] at t
  exact t

theorem insert_last [NeZero n] (s : Mᵀ = -M) (e : K * M = 1)
    (j : Slot n) (w : Bra (Slot n)) :
    gaussian M (w * slot j) = gaussian M (remove (K j) w) := by
  have t := gaussian_contact M (skew_ordered s) (K j) w
  rw [row_cancel e] at t
  exact t

theorem erase (z : Test (Slot n)) (i : Slot n) (w : Bra (Slot n)) :
    remove z (w * slot i) = (z i) • w - remove z w * slot i := by
  have t := remove_raw z (unitRow i) w
  rw [unitRow,dotProduct_single,mul_one] at t
  exact t

theorem erase_single (z : Test (Slot n)) (i : Slot n) :
    remove z (slot i) = z i • 1 := by
  simpa only [one_mul,remove_empty,zero_mul,sub_zero] using erase z i 1

variable [NeZero n]

theorem two (s : Mᵀ = -M) (e : K * M = 1) (i j : Slot n) :
    gaussian M (slot i * slot j) = K j i * gaussian M 1 := by
  rw [insert_last s e,erase_single,map_smul,smul_eq_mul]

theorem four (s : Mᵀ = -M) (e : K * M = 1) (i j k l : Slot n) :
    gaussian M (slot i * slot j * (slot k * slot l)) =
      (K j i * K l k - K k i * K l j + K l i * K k j) * gaussian M 1 := by
  rw [← mul_assoc,insert_last s e,erase,erase,erase_single]
  simp only [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,two s e,smul_eq_mul]
  ring

theorem subtracted (s : Mᵀ = -M) (e : K * M = 1) (i j k l : Slot n) :
    gaussian M ((slot i * slot j - 1) * (slot k * slot l - 1)) =
      ((K j i - 1) * (K l k - 1) - K k i * K l j + K l i * K k j) * gaussian M 1 := by
  simp only [sub_mul,mul_sub,mul_one,one_mul,map_sub,four s e,two s e]
  ring

end ExactContacts.Marked
