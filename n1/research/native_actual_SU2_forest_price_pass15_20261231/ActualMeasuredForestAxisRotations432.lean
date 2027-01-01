import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Tactic

noncomputable section
namespace XuGap.ActualMeasuredForestAxisRotations432
open scoped Matrix BigOperators
open Complex
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01

theorem basis_axis_unitary (a : Fin 3) :
    colorBasis a ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.I_sq]

theorem basis_axis_det (a : Fin 3) : (colorBasis a).det = 1 := by
  fin_cases a <;> norm_num [colorBasis, Matrix.det_fin_two, Complex.I_sq] 

def actualAxisPi (a : Fin 3) : SU2 :=
  ⟨⟨colorBasis a, basis_axis_unitary a⟩, basis_axis_det a⟩

theorem actualAxisPi_fundamental (a : Fin 3) : fundamental (actualAxisPi a) = colorBasis a := rfl

theorem actualAxisPi_conj_color (a b : Fin 3) :
    fundamental (actualAxisPi a) * colorBasis b * star (fundamental (actualAxisPi a)) =
      if a = b then colorBasis b else - colorBasis b := by
  rw [actualAxisPi_fundamental]
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [colorBasis, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply, Complex.I_sq] <;> ring

theorem actualAxisPi_adjoint (a i j : Fin 3) :
    adMatrix (actualAxisPi a) i j =
      if i = j then (if a = i then (1:ℂ) else -1) else 0 := by
  unfold adMatrix
  rw [adjColor_eq_colorCoeff]
  rw [actualAxisPi_conj_color]
  by_cases h : a = j
  · subst j
    by_cases hia : i = a <;> simp [colorCoeff_basis,hia,eq_comm]
  · have hn : - colorBasis j = (-1 : ℂ) • colorBasis j := by simp
    rw [if_neg h, hn, show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num, colorCoeff_smul]
    by_cases hij : i = j
    · subst j
      simp [colorCoeff_basis, h]
    · simp [colorCoeff_basis, hij]

end XuGap.ActualMeasuredForestAxisRotations432

#print axioms XuGap.ActualMeasuredForestAxisRotations432.actualAxisPi_fundamental
#print axioms XuGap.ActualMeasuredForestAxisRotations432.actualAxisPi_conj_color
#print axioms XuGap.ActualMeasuredForestAxisRotations432.actualAxisPi_adjoint
