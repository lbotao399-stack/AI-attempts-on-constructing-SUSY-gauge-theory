import XuGap.OriginalNativeBondTailRadial944

/-! Localized positive comparison in the actual normalized real
compact bond. Same physical vector read; predictor may move by a
thermal-radius amount. The chord triangle is a physical source law. -/
namespace XuGap
noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000
def originalNearbyConstant944:ℝ :=
  (Real.sqrt 2)^3*originalNoiseMomentConstant944 0

theorem originalNativeBondDoubleRatio944 (y:ℝ) (hy:1 ≤ y)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    0 < originalNearbyConstant944 ∧
      (originalNearbyConstant944)⁻¹ ≤ originalNativeBondZ944 (2*y)/originalNativeBondZ944 y :=by
  have h2:2 ≤ 2*y:=by linarith
  have e:=originalCompactNoiseZHalfRatio944 (2*y) h2
  rw [show 2*y/2=y by ring] at e
  have e' : originalNativeBondZ944 y/originalNativeBondZ944 (2*y) ≤ originalNearbyConstant944:=by
    rw [hrad y,hrad (2*y),mul_div_mul_left _ _ (by positivity:(2/Real.pi:ℝ)≠0)]
    exact e
  have hypos:=originalNativeBondZPositive944 y (by linarith)
  have h2pos:=originalNativeBondZPositive944 (2*y) (by linarith)
  have hc:0 < originalNearbyConstant944:=(div_pos hypos h2pos).trans_le e'
  refine ⟨hc,?_⟩
  have h0:originalNativeBondZ944 y ≤ originalNearbyConstant944*originalNativeBondZ944 (2*y):=(div_le_iff₀ h2pos).mp e'
  apply (le_div_iff₀ hypos).mpr
  calc
    _ ≤ originalNearbyConstant944⁻¹*(originalNearbyConstant944*originalNativeBondZ944 (2*y)):=mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hc.le)
    _ = originalNativeBondZ944 (2*y):=by field_simp [hc.ne']


theorem originalNativeBondNearbyDensity944 (y c:ℝ) (hy:1 ≤ y)
    (q r v:SU2)
    (hnear:y*originalNativeBondPrice944 (r*q⁻¹)≤c)
    (htri:originalNativeBondPrice944 (v*q⁻¹)≤
      2*originalNativeBondPrice944 (v*r⁻¹)+2*originalNativeBondPrice944 (r*q⁻¹))
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    Real.exp (-2*c)*originalNearbyConstant944⁻¹*originalNativeBondDensity944 (2*y) r v≤
      originalNativeBondDensity944 y q v:=by
  obtain ⟨hc,hZ⟩:=originalNativeBondDoubleRatio944 y hy hrad
  have h0:0≤y:=by linarith
  have h1:=mul_le_mul_of_nonneg_left htri h0
  have hexp:Real.exp (-2*c)*originalNativeBondRaw944 (2*y) (v*r⁻¹)≤originalNativeBondRaw944 y (v*q⁻¹):=by
    unfold originalNativeBondRaw944
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hz:=originalNativeBondZPositive944 y h0
  have hw:=originalNativeBondZPositive944 (2*y) (by positivity)
  unfold originalNativeBondDensity944
  calc
    _≤Real.exp (-2*c)*(originalNativeBondZ944 (2*y)/originalNativeBondZ944 y)*
      (originalNativeBondRaw944 (2*y) (v*r⁻¹)/originalNativeBondZ944 (2*y)):=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)) (div_nonneg (Real.exp_nonneg _) hw.le)
    _=(Real.exp (-2*c)*originalNativeBondRaw944 (2*y) (v*r⁻¹))/originalNativeBondZ944 y:=by field_simp [hz.ne',hw.ne']; ring
    _≤_:=div_le_div_of_nonneg_right hexp hz.le

#print axioms originalNativeBondDoubleRatio944
#print axioms originalNativeBondNearbyDensity944
end
end XuGap
