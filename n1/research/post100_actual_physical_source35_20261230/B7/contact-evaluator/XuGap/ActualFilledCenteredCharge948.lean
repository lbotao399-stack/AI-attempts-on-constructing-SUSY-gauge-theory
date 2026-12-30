import XuGap.ActualFilledCenteredNative948
import XuGap.ActualU1WilsonFrameU01

/-! The inverse in ActualFilledCenteredNative948 is the literal U01 fixed
charge inverse, and the positive ordinary pair convention reduces to the
ordinary product exactly if the actual supports are disjoint. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1WilsonFrameU01
namespace XuGap.ActualFilledCenteredCharge948
open XuGap.ActualFilledCenteredNative948

theorem chargeSpin_sq : chargeSpin * chargeSpin = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  rw [chargeSpin_literal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (1:Fin 4)=Fin.succ 0 from rfl,
      Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem charge_sq (n : ℕ) : charge (n := n) * charge = -(1 : Op n) := by
  unfold charge
  rw [liftSpin_mul, chargeSpin_sq, liftSpin_neg, liftSpin_one]

theorem charge_inverse_left (n : ℕ) : charge (n := n) * (-charge) = (1 : Op n) := by
  rw [mul_neg, charge_sq, neg_neg]

theorem charge_inverse_right (n : ℕ) : (-charge (n := n)) * charge = (1 : Op n) := by
  rw [neg_mul, charge_sq, neg_neg]

theorem actual_disjoint_pair (n : ℕ) [NeZero n] (f g : NativeRow n)
    (h : ∀ i j : Slot n, i.1 = j.1 → f i = 0 ∨ g j = 0) :
    centered [f,g] = row f * row g := by
  rw [centered_pair, fineContact_zero_of_site_disjoint f g h, map_zero, add_zero]

#print axioms chargeSpin_sq
#print axioms charge_sq
#print axioms charge_inverse_left
#print axioms charge_inverse_right
#print axioms actual_disjoint_pair
end XuGap.ActualFilledCenteredCharge948
end
