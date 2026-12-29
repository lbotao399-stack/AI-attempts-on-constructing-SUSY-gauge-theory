import XuGap.OriginalCompactNoiseMomentMass944

namespace XuGap
open MeasureTheory Set
noncomputable section

def originalNoiseZConstant944 :ℝ:=Real.exp (-1/2)*(2/Real.pi)^2/3

def originalNoiseMomentConstant944 (k:ℕ):ℝ:=
  (1/2:ℝ)^k*(∫ x, originalNoiseGaussian944 k x ∂volume)/originalNoiseZConstant944

theorem originalNoiseZConstantPositive944:0<originalNoiseZConstant944:=by
  unfold originalNoiseZConstant944
  positivity

theorem originalNoiseMomentConstantNonneg944 (k:ℕ):0≤originalNoiseMomentConstant944 k:=by
  unfold originalNoiseMomentConstant944
  exact div_nonneg (mul_nonneg (by positivity) (integral_nonneg (originalNoiseGaussianNonneg944 k)))
    originalNoiseZConstantPositive944.le

theorem originalCompactNoiseNormalizedMoment944 (y:ℝ) (hy:1≤y) (k:ℕ):
    0<originalCompactNoiseZ944 y ∧
      originalCompactNoiseM944 y k/originalCompactNoiseZ944 y≤originalNoiseMomentConstant944 k/y^k:=by
  have hy0:0<y:=by linarith
  let a:=Real.sqrt y
  have ha:0<a:=Real.sqrt_pos.mpr hy0
  have ha2:a^2=y:=Real.sq_sqrt hy0.le
  have hzlower:originalNoiseZConstant944*a⁻¹^3≤originalCompactNoiseZ944 y:=by
    have h:=originalCompactNoiseZLower944 y hy
    unfold originalNoiseZConstant944
    convert h using 1;ring
  have hz:0<originalCompactNoiseZ944 y:=
    (mul_pos originalNoiseZConstantPositive944 (pow_pos (inv_pos.mpr ha) _)).trans_le hzlower
  refine ⟨hz,?_⟩
  apply (div_le_iff₀ hz).mpr
  have hh:0≤originalNoiseMomentConstant944 k/y^k:=
    div_nonneg (originalNoiseMomentConstantNonneg944 k) (pow_nonneg hy0.le _)
  refine (originalCompactNoiseMUpper944 y hy0 k).trans ?_
  calc
    _=(originalNoiseMomentConstant944 k/y^k)*(originalNoiseZConstant944*a⁻¹^3):=by
      change (1/2:ℝ)^k*a⁻¹^(2*k+3)*(∫ x,originalNoiseGaussian944 k x ∂volume)=_
      have he:a⁻¹^(2*k+3)=a⁻¹^3/y^k:=by
        have hh2:(a⁻¹)^2=y⁻¹:=by rw [inv_pow,ha2]
        rw [pow_add,pow_mul,hh2,inv_pow,div_eq_mul_inv,mul_comm]
      rw [he]
      unfold originalNoiseMomentConstant944
      field_simp [hy0.ne',originalNoiseZConstantPositive944.ne']
      ring
    _≤_:=mul_le_mul_of_nonneg_left hzlower hh

#print axioms originalNoiseZConstantPositive944
#print axioms originalNoiseMomentConstantNonneg944
#print axioms originalCompactNoiseNormalizedMoment944
end
end XuGap
