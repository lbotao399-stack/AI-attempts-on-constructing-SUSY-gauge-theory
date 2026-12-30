import XuGap.CrossedKernel
import XuGap.ChargePairs

/-!
# One endpoint in each original spin and colour charge pair
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

open XuGap.ActualU1WilsonFrameU01

variable {n : ℕ}

def halfSpin : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0;0,0,0,0;0,0,1,0;0,0,0,0]

def half (n : ℕ) : Op n := liftSpin halfSpin

theorem half_square : half n * half n = half n := by
  rw [half,liftSpin_mul]
  apply congrArg (liftSpin (n := n))
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [halfSpin,Matrix.mul_apply,Fin.sum_univ_succ]

theorem half_transpose : (half n)ᵀ = half n := by
  have h : halfSpinᵀ = halfSpin := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  ext i j
  simp only [Matrix.transpose_apply,half,liftSpin]
  rw [← Matrix.transpose_apply halfSpin,h]
  simp only [eq_comm (a := j.1),eq_comm (a := j.2.2)]

theorem half_grade : half n * chir = chir * half n := by
  rw [chir,half,liftSpin_mul,liftSpin_mul]
  apply congrArg (liftSpin (n := n))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [halfSpin,gradingSpin,Matrix.mul_apply,Fin.sum_univ_succ]

theorem half_charge : half n * charge = charge * (1-half n) := by
  have h : halfSpin * chargeSpin = chargeSpin - chargeSpin * halfSpin := by
    rw [charge_entries]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [halfSpin,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [mul_sub,mul_one,charge,half,liftSpin_mul,liftSpin_mul,h]
  ext i j
  by_cases h' : i.1 = j.1 ∧ i.2.2 = j.2.2 <;> simp [liftSpin,h']

#print axioms XuGap.WardImbalance.halfSpin
#print axioms XuGap.WardImbalance.half
#print axioms XuGap.WardImbalance.half_square
#print axioms XuGap.WardImbalance.half_transpose
#print axioms XuGap.WardImbalance.half_grade
#print axioms XuGap.WardImbalance.half_charge

end XuGap.WardImbalance
