import XuGap.EquationUnits
import XuGap.SeaLength

/-!
# The actual dual test and its counting length

The two-index contraction uses the inverse charge on the right. Its
transpose, its adjoint and its norm play different roles in the proof.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01
namespace XuGap.Measured.Sea

variable {n : ℕ}

theorem right_charge : charge * -charge (n := n) = 1 := by
  rw [mul_neg,← neg_mul,charge_inverse]

theorem spin_adjoint : star chargeSpin = -chargeSpin := by
  rw [charge_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem dual_isometry : star (-charge (n := n)) * -charge = 1 := by
  rw [star_neg,charge,liftSpin_star,spin_adjoint,liftSpin_neg,neg_neg]
  exact right_charge

def dualRow (v : Slot n → ℂ) : Slot n → ℂ := -charge *ᵥ v

theorem dual_len (v : Slot n → ℂ) : len (dualRow v) = len v :=
  unit_len v _ dual_isometry

theorem dual_move {P : Op n} (h : Pᵀ * charge = charge * P) :
    P * -charge = -charge * Pᵀ := by
  calc
    _ = -charge * (charge * P) * -charge := by
      rw [← mul_assoc,charge_inverse,one_mul]
    _ = _ := by rw [← h,mul_assoc,mul_assoc,right_charge,mul_one]

theorem dual_project {P : Op n} (h : Pᵀ * charge = charge * P)
    (v : Slot n → ℂ) : P *ᵥ dualRow v = dualRow (v ᵥ* P) := by
  rw [dualRow,Matrix.mulVec_mulVec,dual_move h,← Matrix.mulVec_mulVec,
    Matrix.mulVec_transpose,dualRow]

#print axioms XuGap.Measured.Sea.right_charge
#print axioms XuGap.Measured.Sea.spin_adjoint
#print axioms XuGap.Measured.Sea.dual_isometry
#print axioms XuGap.Measured.Sea.dualRow
#print axioms XuGap.Measured.Sea.dual_len
#print axioms XuGap.Measured.Sea.dual_move
#print axioms XuGap.Measured.Sea.dual_project

end XuGap.Measured.Sea
