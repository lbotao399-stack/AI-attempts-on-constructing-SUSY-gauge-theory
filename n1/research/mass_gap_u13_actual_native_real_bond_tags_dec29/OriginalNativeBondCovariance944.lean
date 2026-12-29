import XuGap.OriginalNativeBondNoise944

namespace XuGap
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal)
noncomputable section

theorem originalNativeBondPriceInv944 (u:SU2):
    originalNativeBondPrice944 u⁻¹=originalNativeBondPrice944 u:=by
  unfold originalNativeBondPrice944 traceReal fundamental XuGap.ActualSU2HaarU01.mat
  change 1-(Matrix.trace (star u.val.val)).re/2=1-(Matrix.trace u.val.val).re/2
  rw [show star u.val.val=u.val.valᴴ from rfl,Matrix.trace_conjTranspose,Complex.star_def,Complex.conj_re]

theorem originalNativeBondPriceConj944 (a u:SU2):
    originalNativeBondPrice944 (a*u*a⁻¹)=originalNativeBondPrice944 u:=by
  rw [originalNativeBondPriceCyclic944 (a*u) a⁻¹,←mul_assoc,inv_mul_cancel,one_mul]

theorem originalNativeBondGauge944 (y:ℝ) (a b q v:SU2):
    originalNativeBondDensity944 y (a*q*b⁻¹) (a*v*b⁻¹)=
      originalNativeBondDensity944 y q v:=by
  have h:(a*v*b⁻¹)*(a*q*b⁻¹)⁻¹=a*(v*q⁻¹)*a⁻¹:=by group
  unfold originalNativeBondDensity944 originalNativeBondRaw944
  rw [h,originalNativeBondPriceConj944]

theorem originalNativeBondReverse944 (y:ℝ) (q v:SU2):
    originalNativeBondDensity944 y q⁻¹ v⁻¹=originalNativeBondDensity944 y q v:=by
  unfold originalNativeBondDensity944 originalNativeBondRaw944
  rw [inv_inv,originalNativeBondPriceCyclic944 v⁻¹ q,
    ←show (v*q⁻¹)⁻¹=q*v⁻¹ by group,originalNativeBondPriceInv944]

#print axioms originalNativeBondPriceInv944
#print axioms originalNativeBondPriceConj944
#print axioms originalNativeBondGauge944
#print axioms originalNativeBondReverse944
end
end XuGap
