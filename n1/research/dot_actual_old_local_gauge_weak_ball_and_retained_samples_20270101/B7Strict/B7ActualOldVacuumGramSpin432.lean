import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Tactic

/-! Original Gram plane (4) and signed charge/reflection spin identities.
Actual original ordered Weyl basis, time axis 3. -/
noncomputable section
namespace B7ActualOldVacuumGramSpin
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
theorem gamma4_exact : gammaSpin 3 = !![0,0,1,0;0,0,0,1;1,0,0,0;0,1,0,0] := rfl
def R : Spin := gammaSpin 3 * gradingSpin
def p0 : Spin := (1/2:ℂ) • (1-gammaSpin 3)
def p1 : Spin := (1/2:ℂ) • (1+gammaSpin 3)
def S : Spin := chargeSpin * gammaSpin 3

theorem R_entry : R*p0=gradingSpin*p0:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem R_exit : R*p1=-(gradingSpin*p1):=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem R_square : R*R=-(1:Spin):=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem R_transpose : R.transpose=-R:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem R_J : R.transpose*spinJ*R=spinJ:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem S_charge : S.transpose*chargeSpin*S=-chargeSpin:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem J_R : spinJ*R=chargeSpin*gammaSpin 3:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem p0_idempotent : p0*p0=p0:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]
theorem p1_idempotent : p1*p1=p1:=by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [R,p0,p1,S,chargeSpin,gamma4_exact,gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.one_apply,Matrix.vecMul,dotProduct,Fin.succ]

end B7ActualOldVacuumGramSpin
#print axioms B7ActualOldVacuumGramSpin.R_entry
#print axioms B7ActualOldVacuumGramSpin.R_exit
#print axioms B7ActualOldVacuumGramSpin.S_charge
