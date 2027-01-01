import ActualOldNativeGaussianCovariancePartition432
import ActualOldNativeHaarGaussianConstant432
/-! Match the exact original finite Gaussian partition at the
actual unscaled covariance C (held physical angle = g z)
to the exact Haar density at zero and the g-Jacobian of all
three-color link slots.  This is the scalar normalization only,
not a replacement of curved Haar by flat Gaussian. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
theorem actualOldNativeHaarGaussianConstantPow432 (y:ℝ)(hy:0<y):
    actualOldNativeHaarGaussianConstant432 y=
      ((Real.sqrt y)⁻¹*Real.sqrt (2*Real.pi))^3*actualOldNativePauliDensity432 0:=by
  let g:ℝ:=(Real.sqrt y)⁻¹
  have hg:0≤g:=by dsimp [g];positivity
  unfold actualOldNativeHaarGaussianConstant432
  change (2*Real.pi*g^2)^((3:ℝ)/2)*_ = (g*Real.sqrt (2*Real.pi))^3*_
  have hp:(2*Real.pi*g^2)^((3:ℝ)/2)=(Real.sqrt (2*Real.pi*g^2))^3:=by
    calc
      _=((2*Real.pi*g^2)^(1/2:ℝ))^((3:ℕ):ℝ):=by
        rw [←Real.rpow_mul (by positivity)]
        congr 1
        norm_num
      _=((2*Real.pi*g^2)^(1/2:ℝ))^3:=Real.rpow_natCast _ 3
      _=_:=by rw [Real.sqrt_eq_rpow]
  rw [hp,Real.sqrt_mul (by positivity:0≤2*Real.pi),Real.sqrt_sq hg]
  ring
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeHaarGaussianPartitionFactor432 (C:Matrix I I ℝ)(hC:C.PosDef)
    (n:ℕ)(hc:Fintype.card I=3*n)(y:ℝ)(hy:0<y):
    (((Real.sqrt y)⁻¹)^3*actualOldNativePauliDensity432 0)^n*
        originalGaussianPartition944 C⁻¹=
      (actualOldNativeHaarGaussianConstant432 y)^n*Real.sqrt C.det:=by
  have h:=actualOldNativeGaussianCovariancePartition432 C hC 1 (by norm_num)
  simp only [one_smul,mul_one] at h
  rw [h,hc,actualOldNativeHaarGaussianConstantPow432 y hy,pow_mul]
  simp only [mul_pow]
  ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHaarGaussianConstantPow432
#print axioms Step17Source.Occupied.Marked.actualOldNativeHaarGaussianPartitionFactor432
