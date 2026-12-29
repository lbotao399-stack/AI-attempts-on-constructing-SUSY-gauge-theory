import XuGap.OriginalNativeBondNoise944

/-! Literal conditional raw noise normalized likelihood at a change of y;
actual SU2 Haar density and same held predictor. Exact one-link first and
second moments, no independent probability or Gaussian approximation. -/
noncomputable section
namespace XuGap.ActualStationaryNativeRawLikelihood948
open MeasureTheory
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)

def likelihood (y δ:ℝ)(q v:SU2):ℝ:=
  Real.exp (-δ*originalNativeBondPrice944 (v*q⁻¹))*
    originalNativeBondZ944 y/originalNativeBondZ944 (y+δ)

theorem density_likelihood (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(q v:SU2):
    originalNativeBondDensity944 y q v*likelihood y δ q v=
      originalNativeBondDensity944 (y+δ) q v:=by
  have hz:originalNativeBondZ944 y≠0:=(originalNativeBondZPositive944 y hy).ne'
  have hz':originalNativeBondZ944 (y+δ)≠0:=(originalNativeBondZPositive944 _ hy').ne'
  unfold originalNativeBondDensity944 originalNativeBondRaw944 likelihood
  rw [show -(y+δ)*originalNativeBondPrice944 (v*q⁻¹)=
    -y*originalNativeBondPrice944 (v*q⁻¹)+ -δ*originalNativeBondPrice944 (v*q⁻¹) by ring,
    Real.exp_add]
  field_simp
  ring

theorem density_likelihood_sq (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(hy'':0≤y+2*δ)(q v:SU2):
    originalNativeBondDensity944 y q v*(likelihood y δ q v)^2=
      (originalNativeBondZ944 (y+2*δ)*originalNativeBondZ944 y/
        (originalNativeBondZ944 (y+δ))^2)*originalNativeBondDensity944 (y+2*δ) q v:=by
  have hz:originalNativeBondZ944 y≠0:=(originalNativeBondZPositive944 y hy).ne'
  have hz':originalNativeBondZ944 (y+δ)≠0:=(originalNativeBondZPositive944 _ hy').ne'
  have hz'':originalNativeBondZ944 (y+2*δ)≠0:=(originalNativeBondZPositive944 _ hy'').ne'
  unfold originalNativeBondDensity944 originalNativeBondRaw944 likelihood
  rw [show -(y+2*δ)*originalNativeBondPrice944 (v*q⁻¹)=
    -y*originalNativeBondPrice944 (v*q⁻¹)+
       (-δ*originalNativeBondPrice944 (v*q⁻¹)+ -δ*originalNativeBondPrice944 (v*q⁻¹)) by ring,
    Real.exp_add,Real.exp_add]
  field_simp
  ring

theorem likelihood_mean (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(q:SU2):
    (∫ v:SU2,originalNativeBondDensity944 y q v*likelihood y δ q v ∂gaugeHaar)=1:=by
  simp_rw [density_likelihood y δ hy hy' q]
  exact originalNativeBondUnit944 _ hy' q

theorem likelihood_second (y δ:ℝ)(hy:0≤y)(hy':0≤y+δ)(hy'':0≤y+2*δ)(q:SU2):
    (∫ v:SU2,originalNativeBondDensity944 y q v*(likelihood y δ q v)^2 ∂gaugeHaar)=
      originalNativeBondZ944 (y+2*δ)*originalNativeBondZ944 y/(originalNativeBondZ944 (y+δ))^2:=by
  simp_rw [density_likelihood_sq y δ hy hy' hy'' q]
  rw [integral_const_mul,originalNativeBondUnit944 _ hy'' q,mul_one]

end XuGap.ActualStationaryNativeRawLikelihood948
end
#print axioms XuGap.ActualStationaryNativeRawLikelihood948.density_likelihood
#print axioms XuGap.ActualStationaryNativeRawLikelihood948.density_likelihood_sq
#print axioms XuGap.ActualStationaryNativeRawLikelihood948.likelihood_mean
#print axioms XuGap.ActualStationaryNativeRawLikelihood948.likelihood_second
