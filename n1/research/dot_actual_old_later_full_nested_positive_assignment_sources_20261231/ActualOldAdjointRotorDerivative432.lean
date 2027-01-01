import ActualOldNativeRotorSmooth432
import XuGap.ActualU1AdjointAlgebraU01
import XuGap.ActualU1MatrixSpectralU01
import Mathlib.Tactic.NoncommRing

/-! Literal original iPauli adjoint rotor derivative in actual
3-color basis, exact signed 2-plane generator and global
operator norm≤2. No physical −1/2 until original D strike. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1MatrixSpectralU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section

def actualOldAdjointGenerator432(a:Fin 3):Mat3:=
  ![!![0,0,0;0,0,2;0,-2,0],
    !![0,0,-2;0,0,0;2,0,0],
    !![0,2,0;-2,0,0;0,0,0]] a

def actualOldAdjointAxisProjection432(a:Fin 3):Mat3:=
  Matrix.diagonal (fun b=>if b=a then 1 else 0)

theorem actualOldAdjointGenerator_skew432(a:Fin 3):
    star (actualOldAdjointGenerator432 a)=-actualOldAdjointGenerator432 a:=by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualOldAdjointGenerator432,Matrix.star_apply]

theorem actualOldAdjointGenerator_square432(a:Fin 3):
    actualOldAdjointGenerator432 a*actualOldAdjointGenerator432 a=
      (-4:ℂ) • (1-actualOldAdjointAxisProjection432 a):=by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualOldAdjointGenerator432,actualOldAdjointAxisProjection432,
      Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply]

theorem actualOldAdjointGenerator_axis432(a:Fin 3):
    actualOldAdjointGenerator432 a*actualOldAdjointAxisProjection432 a=0:=by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [actualOldAdjointGenerator432,actualOldAdjointAxisProjection432,
      Matrix.mul_apply,Fin.sum_univ_three]

theorem actualOldAdjointGenerator_norm432(a:Fin 3):
    ‖actualOldAdjointGenerator432 a‖≤2:=by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (actualOldAdjointGenerator432 a)
  change ‖star (actualOldAdjointGenerator432 a)*actualOldAdjointGenerator432 a‖=
      ‖actualOldAdjointGenerator432 a‖*‖actualOldAdjointGenerator432 a‖ at h
  rw [actualOldAdjointGenerator_skew432,neg_mul,actualOldAdjointGenerator_square432,
    ←smul_neg,←neg_smul] at h
  have hP:‖1-actualOldAdjointAxisProjection432 a‖≤1:=by
    unfold actualOldAdjointAxisProjection432
    rw [←Matrix.diagonal_one,←Matrix.diagonal_sub]
    exact diagonal_norm_le _ 1 (by norm_num) (fun i=>by by_cases hi:i=a <;> simp [hi])
  have h4:‖(4:ℂ) • (1-actualOldAdjointAxisProjection432 a)‖≤4:=by
    rw [norm_smul,show ‖(4:ℂ)‖=4 by norm_num]
    linarith
  nlinarith [norm_nonneg (actualOldAdjointGenerator432 a)]

/-- Exact actual quaternion-conjugation matrix for the original
native colorCurve, in the original C_0,C_1,C_2 ordering. -/
theorem actualOldAdjointColorCurveFormula432(a:Fin 3)(τ:ℝ):
    adMatrix (colorCurve a τ)=actualOldAdjointAxisProjection432 a+
      (Real.cos (2*τ):ℂ) • (1-actualOldAdjointAxisProjection432 a)+
      ((Real.sin (2*τ)/2:ℝ):ℂ) • actualOldAdjointGenerator432 a:=by
  have htr:=Real.sin_sq_add_cos_sq τ
  have hcos:=Real.cos_two_mul τ
  have hsin:=Real.sin_two_mul τ
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [adMatrix,adjColor_eq_colorCoeff,colorCoeff_formula,fund_mul,fund_inv,
      colorCurve,rotor,actualOldAdjointAxisProjection432,actualOldAdjointGenerator432,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,Matrix.one_apply,
      hcos,hsin,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;>
    apply Complex.ext <;> simp <;> nlinarith

theorem actualOldAdjointColorCurve_deriv432(a:Fin 3)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>adMatrix (colorCurve a t))
      (actualOldAdjointGenerator432 a*adMatrix (colorCurve a τ)) τ:=by
  simp_rw [actualOldAdjointColorCurveFormula432]
  have hc:HasDerivAt (fun t:ℝ=>(Real.cos (2*t):ℂ))
      (-2*(Real.sin (2*τ):ℂ)) τ:=by
    convert ((Real.hasDerivAt_cos (2*τ)).comp τ ((hasDerivAt_id τ).const_mul 2)).ofReal_comp using 1 <;> ring
  have hs:HasDerivAt (fun t:ℝ=>((Real.sin (2*t)/2:ℝ):ℂ))
      (Real.cos (2*τ):ℂ) τ:=by
    convert (((Real.hasDerivAt_sin (2*τ)).comp τ ((hasDerivAt_id τ).const_mul 2)).div_const 2).ofReal_comp using 1 <;> ring
  have hDer:=((hasDerivAt_const τ (actualOldAdjointAxisProjection432 a)).add
    (hc.smul_const (1-actualOldAdjointAxisProjection432 a))).add
      (hs.smul_const (actualOldAdjointGenerator432 a))
  convert hDer using 1
  rw [mul_add,mul_add,actualOldAdjointGenerator_axis432,mul_smul_comm,
    mul_smul_comm,mul_sub,mul_one,actualOldAdjointGenerator_axis432,sub_zero,
    actualOldAdjointGenerator_square432]
  module

/-- Same actual physical left product colorCurve(t)*u; true
adjoint homomorphism, one fixed initial u. The complete
3-color derivative norm bound is 2 for all real τ. -/
theorem actualOldAdjointRotor_deriv432 (u:SU2)(a:Fin 3)(τ:ℝ):
    HasDerivAt (fun t:ℝ=>adMatrix (colorCurve a t*u))
      (actualOldAdjointGenerator432 a*adMatrix (colorCurve a τ*u)) τ∧
      ‖actualOldAdjointGenerator432 a*adMatrix (colorCurve a τ*u)‖≤2:=by
  constructor
  · simp_rw [adjoint_mul]
    simpa [mul_assoc] using
      (actualOldAdjointColorCurve_deriv432 a τ).mul_const (adMatrix u)
  · have hU:‖adMatrix (colorCurve a τ*u)‖=1:=unitary_norm _ (adjoint_unitaryL _)
    exact (norm_mul_le _ _).trans (by rw [hU,mul_one];exact actualOldAdjointGenerator_norm432 a)

end
end XuGap.ActualMicroscopicRowsU01
