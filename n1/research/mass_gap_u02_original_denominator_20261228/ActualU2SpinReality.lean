import XuGap.ActualU2GaugeMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 2000
set_option maxHeartbeats 3000000
namespace XuGap.ActualU2SpinReality
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU2GWAlgebra
variable {n:ℕ} [NeZero n]

def J : Op n := liftSpin spinJ

theorem liftSpin_transpose (M:SpinM) : (liftSpin (n:=n) M)ᵀ=liftSpin Mᵀ := by
  ext i j
  by_cases h:i.1=j.1 ∧ i.2.2=j.2.2
  · have h' : j.1=i.1 ∧ j.2.2=i.2.2 := ⟨h.1.symm,h.2.symm⟩
    change (if j.1=i.1 ∧ j.2.2=i.2.2 then M j.2.1 i.2.1 else 0) = (if i.1=j.1 ∧ i.2.2=j.2.2 then M j.2.1 i.2.1 else 0)
    rw [if_pos h,if_pos h']
  · have h' : ¬(j.1=i.1 ∧ j.2.2=i.2.2) := by intro hh; exact h ⟨hh.1.symm,hh.2.symm⟩
    change (if j.1=i.1 ∧ j.2.2=i.2.2 then M j.2.1 i.2.1 else 0) = (if i.1=j.1 ∧ i.2.2=j.2.2 then M j.2.1 i.2.1 else 0)
    rw [if_neg h,if_neg h']

theorem spinJ_transpose : spinJᵀ= -spinJ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinJ]
theorem spinJ_square : spinJ*spinJ= -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [spinJ,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem grading_transpose : gradingSpinᵀ=gradingSpin := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gradingSpin]
theorem grading_spinJ_commute : gradingSpin*spinJ=spinJ*gradingSpin := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [gradingSpin,spinJ,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem gamma_transpose_form (μ:Fin 4) : (gammaSpin μ)ᵀ=
    if μ=0 ∨ μ=2 then -gammaSpin μ else gammaSpin μ := by
  fin_cases μ <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [gammaSpin,Matrix.transpose_apply]

theorem gamma_transpose_spinJ (μ:Fin 4) : (gammaSpin μ)ᵀ*spinJ=spinJ*gammaSpin μ := by
  rw [gamma_transpose_form]
  fin_cases μ <;> (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [spinJ,gammaSpin,Matrix.mul_apply,Fin.sum_univ_four] <;>
    simp only [show (2:Fin 4)=Fin.succ (Fin.succ 0) from rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) from rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ,Matrix.cons_val_zero] <;> norm_num

theorem J_transpose : (J (n:=n))ᵀ= -J := by
  unfold J
  rw [liftSpin_transpose,spinJ_transpose,liftSpin_neg]
theorem J_square : J (n:=n)*J= -1 := by
  unfold J
  rw [liftSpin_mul,spinJ_square,liftSpin_neg,liftSpin_one]
theorem chir_transpose : (chir (n:=n))ᵀ=chir := by
  unfold chir
  rw [liftSpin_transpose,grading_transpose]
theorem chir_J_commute : chir (n:=n)*J=J*chir := by
  unfold chir J
  rw [liftSpin_mul,liftSpin_mul,grading_spinJ_commute]
theorem charge_eq : charge (n:=n)= -J*chir := by
  unfold charge chargeSpin chir J
  rw [←liftSpin_neg,←liftSpin_mul]
theorem charge_transpose : (charge (n:=n))ᵀ= -charge := by
  rw [charge_eq,Matrix.transpose_mul,Matrix.transpose_neg,J_transpose,chir_transpose,neg_neg,neg_mul,neg_neg,chir_J_commute]

theorem shift_real_transpose (U:Config n) (μ:Fin 4) : (shift U μ)ᵀ=star (shift U μ) := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,shift]
  split <;> simp [spinSeam,Complex.conj_ofReal] <;> split <;> simp

theorem lap_transpose (U:Config n) (μ:Fin 4) : (wilsonLap U μ)ᵀ=wilsonLap U μ := by
  have h := congrArg Matrix.transpose (shift_real_transpose U μ)
  unfold wilsonLap
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,Matrix.transpose_add,shift_real_transpose U μ,←h,Matrix.transpose_transpose,add_comm]
theorem diff_transpose (U:Config n) (μ:Fin 4) : (wilsonDiff U μ)ᵀ= -wilsonDiff U μ := by
  have h := congrArg Matrix.transpose (shift_real_transpose U μ)
  unfold wilsonDiff
  rw [Matrix.transpose_smul,Matrix.transpose_sub,shift_real_transpose U μ,←h,Matrix.transpose_transpose,←neg_sub,smul_neg]

theorem liftSpin_shift_star_commute (M:SpinM) (U:Config n) (μ:Fin 4) :
    liftSpin M * star (shift U μ)=star (shift U μ)*liftSpin M := by
  have h := congrArg star (liftSpin_shift_commute (star M) U μ).eq
  rw [star_mul,star_mul,liftSpin_star,star_star] at h
  exact h.symm

theorem liftSpin_lap_commute (M:SpinM) (U:Config n) (μ:Fin 4) :
    liftSpin M*wilsonLap U μ=wilsonLap U μ*liftSpin M := by
  unfold wilsonLap
  simp only [mul_sub,sub_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  rw [(liftSpin_shift_commute M U μ).eq,liftSpin_shift_star_commute]

theorem liftSpin_diff_commute (M:SpinM) (U:Config n) (μ:Fin 4) :
    liftSpin M*wilsonDiff U μ=wilsonDiff U μ*liftSpin M := by
  unfold wilsonDiff
  simp only [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  rw [(liftSpin_shift_commute M U μ).eq,liftSpin_shift_star_commute]

theorem lift_gamma_J (μ:Fin 4) : (liftSpin (n:=n) (gammaSpin μ))ᵀ*J=J*liftSpin (gammaSpin μ) := by
  unfold J
  rw [liftSpin_transpose,liftSpin_mul,liftSpin_mul,gamma_transpose_spinJ]

theorem chir_gamma_anti (μ:Fin 4) : chir (n:=n)*liftSpin (gammaSpin μ)=-(liftSpin (gammaSpin μ)*chir) := by
  unfold chir
  rw [liftSpin_mul,liftSpin_mul,grading_gamma,liftSpin_neg]

theorem wilson_H_J_bilinear (U:Config n) : (wilsonH U)ᵀ*J=J*wilsonH U := by
  unfold wilsonH wilsonX
  rw [Matrix.transpose_mul,chir_transpose,Matrix.transpose_add,Matrix.transpose_neg,Matrix.transpose_one,
    Matrix.transpose_sum,add_mul,add_mul,Finset.sum_mul,Finset.sum_mul,←mul_assoc J chir, mul_add,Finset.mul_sum]
  simp only [neg_mul,one_mul,mul_neg,mul_one]
  rw [chir_J_commute]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  rw [Matrix.transpose_add,Matrix.transpose_mul,lap_transpose,diff_transpose,add_mul,add_mul,mul_add]
  congr 1
  · have h1 : wilsonLap U μ*chir=chir*wilsonLap U μ := (liftSpin_lap_commute gradingSpin U μ).symm
    have h2 : wilsonLap U μ*J=J*wilsonLap U μ := (liftSpin_lap_commute spinJ U μ).symm
    calc
      _ = chir*(wilsonLap U μ*J) := by rw [h1,mul_assoc]
      _ = chir*J*wilsonLap U μ := by rw [h2,mul_assoc]
      _ = _ := by rw [chir_J_commute]
  · let A := wilsonDiff U μ
    let M := liftSpin (n:=n) (gammaSpin μ)
    have h1 : A*chir=chir*A := (liftSpin_diff_commute gradingSpin U μ).symm
    have h2 : A*J=J*A := (liftSpin_diff_commute spinJ U μ).symm
    have h3 : A*M=M*A := (liftSpin_diff_commute (gammaSpin μ) U μ).symm
    have h4 : Mᵀ*J=J*M := lift_gamma_J μ
    have h5 : -(M*chir)=chir*M := (chir_gamma_anti μ).symm
    change (-A*Mᵀ)*chir*J=J*chir*(M*A)
    calc
      _ = -(A*(Mᵀ*(chir*J))) := by simp [mul_assoc]
      _ = -(A*(Mᵀ*(J*chir))) := by rw [chir_J_commute]
      _ = -(A*((J*M)*chir)) := by rw [←mul_assoc Mᵀ J chir,h4]
      _ = A*(J*(-(M*chir))) := by simp [mul_assoc]
      _ = A*(J*(chir*M)) := by rw [h5]
      _ = J*(A*(chir*M)) := by rw [←mul_assoc A J,h2,mul_assoc]
      _ = J*(chir*(A*M)) := by rw [←mul_assoc A chir,h1,mul_assoc]
      _ = _ := by rw [h3,mul_assoc]

#print axioms liftSpin_shift_star_commute
#print axioms liftSpin_lap_commute
#print axioms liftSpin_diff_commute
#print axioms lift_gamma_J
#print axioms chir_gamma_anti
#print axioms wilson_H_J_bilinear
#print axioms liftSpin_transpose
#print axioms spinJ_transpose
#print axioms spinJ_square
#print axioms grading_transpose
#print axioms grading_spinJ_commute
#print axioms gamma_transpose_form
#print axioms gamma_transpose_spinJ
#print axioms J_transpose
#print axioms J_square
#print axioms chir_transpose
#print axioms chir_J_commute
#print axioms charge_eq
#print axioms charge_transpose
#print axioms shift_real_transpose
#print axioms lap_transpose
#print axioms diff_transpose
end
end XuGap.ActualU2SpinReality
