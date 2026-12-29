import XuGap.OriginalNativeOddCutRoster944

namespace XuGap
noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeHaarConjRead944 (c:SU2) (f:SU2→ℝ):
    (∫ u:SU2,f (c⁻¹*u*c) ∂gaugeHaar)=∫ u:SU2,f u ∂gaugeHaar:=by
  letI:=originalNativeHaarRight944
  calc
    _=∫ u:SU2,f (u*c) ∂gaugeHaar:=
      integral_mul_left_eq_self (fun u:SU2=>f (u*c)) c⁻¹
    _=_:=integral_mul_right_eq_self f c

theorem originalNativeIdentityDensityConj944 (y:ℝ) (c u:SU2):
    originalNativeBondDensity944 y 1 (c⁻¹*u*c)=originalNativeBondDensity944 y 1 u:=by
  have h:=originalNativeBondPriceConj944 c⁻¹ u
  rw [inv_inv] at h
  unfold originalNativeBondDensity944 originalNativeBondRaw944
  simp only [inv_one,mul_one,h]

def originalNativeRotatedDirection944 (c u:SU2):ℝ :=
  originalNativeCos944 (originalNativeDirection944*(c⁻¹*u*c))

theorem originalNativeRotatedMgf944 (y t:ℝ) (hy:0<y) (c:SU2):
    (∫ u:SU2,Real.exp (t*originalNativeRotatedDirection944 c u)*
      originalNativeBondDensity944 y 1 u ∂gaugeHaar)≤Real.exp (t^2/(2*y)):=by
  let f:=fun u:SU2=>Real.exp (t*originalNativeCos944 (originalNativeDirection944*u))*
    originalNativeBondDensity944 y 1 u
  have h(u:SU2):Real.exp (t*originalNativeRotatedDirection944 c u)*originalNativeBondDensity944 y 1 u=
      f (c⁻¹*u*c):=by
    simp [f,originalNativeRotatedDirection944,originalNativeIdentityDensityConj944]
  simp_rw [h]
  rw [originalNativeHaarConjRead944]
  exact originalNativeDirectionMgf944 y t hy

/-- Actual arbitrary earlier-held color orientation, same compact radial
log cutoff. J is rotated by the native SU2 conjugation representative. -/
theorem originalNativeRotatedOddMgf944 (y t C:ℝ) (hy:0<y) (hC:0≤C)
    (c:SU2) (g:SU2→ℝ) (hg:Continuous g) (hodd:∀ u,g u⁻¹= -g u)
    (hbound:∀ u,|g u|≤C*|originalNativeRotatedDirection944 c u|):
    (∫ u:SU2,Real.exp (t*g u)*originalNativeBondDensity944 y 1 u ∂gaugeHaar)≤
      Real.exp ((C*t)^2/(2*y)):=by
  let G:=fun u:SU2=>g (c*u*c⁻¹)
  have hG:Continuous G:=hg.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hGo(u:SU2):G u⁻¹= -G u:=by
    unfold G
    rw [show c*u⁻¹*c⁻¹=(c*u*c⁻¹)⁻¹ by group]
    exact hodd _
  have hGb(u:SU2):|G u|≤C*|originalNativeCos944 (originalNativeDirection944*u)|:=by
    have h:=hbound (c*u*c⁻¹)
    unfold originalNativeRotatedDirection944 at h
    rw [show c⁻¹*(c*u*c⁻¹)*c=u by group] at h
    exact h
  have h:=originalNativeOddCutMgf944 y t C hy hC G hG hGo hGb
  let f:=fun u:SU2=>Real.exp (t*g u)*originalNativeBondDensity944 y 1 u
  have he(u:SU2):Real.exp (t*G u)*originalNativeBondDensity944 y 1 u=f (c*u*c⁻¹):=by
    unfold G f
    rw [show c*u*c⁻¹=(c⁻¹)⁻¹*u*c⁻¹ by simp,originalNativeIdentityDensityConj944]
  simp_rw [he] at h
  rw [show (∫ u:SU2,f (c*u*c⁻¹) ∂gaugeHaar)=∫ u:SU2,f u ∂gaugeHaar from
    (by simpa only [inv_inv] using originalNativeHaarConjRead944 c⁻¹ f)] at h
  exact h

theorem originalNativeRotatedOddPredictorMgf944 (y t C:ℝ) (hy:0<y) (hC:0≤C)
    (c q:SU2) (g:SU2→ℝ) (hg:Continuous g) (hodd:∀ u,g u⁻¹= -g u)
    (hbound:∀ u,|g u|≤C*|originalNativeRotatedDirection944 c u|):
    (∫ v:SU2,Real.exp (t*g (v*q⁻¹))*originalNativeBondDensity944 y q v ∂gaugeHaar)≤
      Real.exp ((C*t)^2/(2*y)):=by
  let f:=fun u:SU2=>Real.exp (t*g u)*originalNativeBondDensity944 y 1 u
  have e(v:SU2):Real.exp (t*g (v*q⁻¹))*originalNativeBondDensity944 y q v=f (v*q⁻¹):=by
    simp [f,originalNativeBondDensity944]
  simp_rw [e]
  letI:=originalNativeHaarRight944
  rw [integral_mul_right_eq_self]
  exact originalNativeRotatedOddMgf944 y t C hy hC c g hg hodd hbound

#print axioms originalNativeHaarConjRead944
#print axioms originalNativeIdentityDensityConj944
#print axioms originalNativeRotatedMgf944
#print axioms originalNativeRotatedOddMgf944
#print axioms originalNativeRotatedOddPredictorMgf944
end
end XuGap
