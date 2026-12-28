import BareSeries

/-!
# Charge commutation at the original Wilson spin indices
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}

def spinAct (n : ℕ) : Op n := liftSpin spinJ

theorem spin_transpose (n : ℕ) : (spinAct n)ᵀ = -spinAct n := by
  have e : spinJᵀ = -spinJ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinJ]
  ext i j
  rw [transpose_apply,neg_apply,spinAct,liftSpin,liftSpin]
  by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2
  · rw [if_pos ⟨h.1.symm,h.2.symm⟩,if_pos h]
    exact congrFun (congrFun e i.2.1) j.2.1
  rw [if_neg h,if_neg (fun u => h ⟨u.1.symm,u.2.symm⟩),neg_zero]

theorem right_spin (D : Op n) (L : Matrix (Fin 4) (Fin 4) ℂ) (i j : Slot n) :
    (D * (liftSpin L : Op n)) i j = ∑ r, D i (j.1,r,j.2.2) * L r j.2.1 := by
  simp [Matrix.mul_apply,Slot,Fintype.sum_prod_type,liftSpin,ite_and]

theorem left_spin (D : Op n) (L : Matrix (Fin 4) (Fin 4) ℂ) (i j : Slot n) :
    ((liftSpin L : Op n) * D) i j = ∑ r, L i.2.1 r * D (i.1,r,i.2.2) j := by
  simp [Matrix.mul_apply,Slot,Fintype.sum_prod_type,liftSpin,ite_and]

theorem real_lift (n : ℕ) (D : Matrix (Fin 4) (Fin 4) ℂ) (h : jReal spinJ D) :
    jReal (spinAct n) (liftSpin D) := by
  unfold jReal spinAct
  ext i j
  rw [right_spin,left_spin]
  by_cases e : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [liftSpin,Matrix.map_apply,if_pos e]
    exact congrFun (congrFun h i.2.1) j.2.1
  simp [liftSpin,e]

theorem real_grading : jReal spinJ gradingSpin := by
  unfold jReal
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [spinJ,gradingSpin,
    Matrix.mul_apply,Fin.sum_univ_four] <;> simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num

theorem real_clifford (μ : Fin 4) : jReal spinJ (gammaSpin μ) := by
  unfold jReal
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;> norm_num [spinJ,gammaSpin,
    Matrix.mul_apply,Fin.sum_univ_four] <;> simp only [show (2:Fin 4) = Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4) = Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3) = Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,
      Matrix.cons_val_zero] <;> norm_num

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_transpose
#print axioms XuGap.MagneticGrid.right_spin
#print axioms XuGap.MagneticGrid.left_spin
#print axioms XuGap.MagneticGrid.real_lift
#print axioms XuGap.MagneticGrid.real_grading
#print axioms XuGap.MagneticGrid.real_clifford
