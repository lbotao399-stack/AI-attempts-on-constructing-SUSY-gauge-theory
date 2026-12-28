import XuGap.ContactShear
import XuGap.PackedRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Reassembling the full charge action from oriented two-slot contractions
-/

attribute [local instance] slot_nonzero
variable {n : ℕ} [NeZero n]

def sweep (n k : ℕ) [NeZero n] (f : Test (Slot n)) : Test (Slot n) :=
  ∑ j : Fin k, f (labelAt n j.val) • (unitRow (labelAt n j.val) ᵥ* charge)

theorem sweep_next (k : ℕ) (f : Test (Slot n)) :
    sweep n (k+1) f = sweep n k f + f (labelAt n k) • (unitRow (labelAt n k) ᵥ* charge) := by
  rw [sweep,Fin.sum_univ_castSucc]
  rfl

theorem sweep_empty (f : Test (Slot n)) : sweep n 0 f = 0 := by
  simp only [sweep,univ_eq_empty,sum_empty]

theorem sweep_pair (k : ℕ) (e : Even k) (h : k+2 ≤ slotCount n) (f : Test (Slot n)) :
    sweep n (k+2) f = sweep n k f + kick (unitRow (labelAt n k)) (unitRow (labelAt n (k+1))) f := by
  have t : unitRow (labelAt n (k+1)) ᵥ* charge = -unitRow (labelAt n k) := by
    rw [← row_pair k e h,Matrix.vecMul_vecMul,charge_square,Matrix.vecMul_neg,Matrix.vecMul_one]
  rw [sweep_next,sweep_next,t,row_pair k e h,add_assoc,kick,smul_neg,sub_eq_add_neg]
  simp only [unitRow,single_dotProduct,one_mul]

theorem sweep_full (f : Test (Slot n)) :
    sweep n (slotCount n) f = f ᵥ* charge := by
  let p := (packed n).trans (slotOrder n).symm
  rw [Matrix.vecMul_eq_sum,← Equiv.sum_comp p]
  apply sum_congr rfl
  intro i _
  have e : labelAt n i.val = p i := by rw [labelAt,posAt_index]; rfl
  rw [e,unitRow,Matrix.single_one_vecMul]

#print axioms XuGap.OriginalMeasure.Occupied.sweep_next
#print axioms XuGap.OriginalMeasure.Occupied.sweep_empty
#print axioms XuGap.OriginalMeasure.Occupied.sweep_pair
#print axioms XuGap.OriginalMeasure.Occupied.sweep_full

end XuGap.OriginalMeasure.Occupied
