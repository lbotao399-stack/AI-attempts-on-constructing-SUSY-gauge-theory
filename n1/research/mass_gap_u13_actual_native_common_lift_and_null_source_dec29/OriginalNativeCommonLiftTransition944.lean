import XuGap.NativePTransitions947
import XuGap.OriginalNativeCommonLiftFrame944

/-! Actual P transition representatives from the native magnetic
bundle are genuine elements of the same physical SU2, not arbitrary
unitary adjoint rotations. Keep their fundamental central signs
before converting color transport. -/
namespace XuGap
open scoped Matrix
open Matrix Complex
open XuGap.NativePTransitions947
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental)
noncomputable section

theorem originalGamma1Special944:gamma1Mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma1Mat,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
  · simp [gamma1Mat,Matrix.det_fin_two,Complex.I_mul_I]

theorem originalGamma2Special944:gamma2Mat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gamma2Mat,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · simp [gamma2Mat,Matrix.det_fin_two]

def originalGamma1SU2944:SU2:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ originalGamma1Special944).choose

def originalGamma2SU2944:SU2:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ originalGamma2Special944).choose

theorem originalGamma1Read944:fundamental originalGamma1SU2944=gamma1Mat:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ originalGamma1Special944).choose_spec

theorem originalGamma2Read944:fundamental originalGamma2SU2944=gamma2Mat:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ originalGamma2Special944).choose_spec

theorem originalRotationSpecial944 (t:ℝ):diagonalRotation t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ:=by
  have h₁:star (diagonalRotation t)=diagonalRotation (-t):=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonalRotation,Matrix.diagonal_apply,Complex.star_def,←Complex.exp_conj,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change star (diagonalRotation t)*diagonalRotation t=1
    rw [h₁,←diagonalRotation_add,neg_add_cancel,diagonalRotation_zero]
  · simp [diagonalRotation,Matrix.det_diagonal,Fin.prod_univ_two,←Complex.exp_add]

def originalRotationSU2944 (t:ℝ):SU2:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ (originalRotationSpecial944 t)).choose

theorem originalRotationRead944 (t:ℝ):fundamental (originalRotationSU2944 t)=diagonalRotation t:=
  (XuGap.ActualSU2HaarU01.mat_surjective_special _ (originalRotationSpecial944 t)).choose_spec

theorem originalFundamentalMul944 (u v:SU2):
    fundamental (u*v)=fundamental u*fundamental v:=rfl

theorem originalRotationSU2Add944 (s t:ℝ):
    originalRotationSU2944 (s+t)=originalRotationSU2944 s*originalRotationSU2944 t:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental _=fundamental _
  rw [originalFundamentalMul944,originalRotationRead944,originalRotationRead944,originalRotationRead944,diagonalRotation_add]

#print axioms originalGamma1Special944
#print axioms originalGamma2Special944
#print axioms originalGamma1Read944
#print axioms originalGamma2Read944
#print axioms originalRotationSpecial944
#print axioms originalRotationRead944
#print axioms originalRotationSU2Add944
end
end XuGap
