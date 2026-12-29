import XuGap.OriginalNativeBondNearby944
import XuGap.OriginalNativeChordTriangle944

namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1200000

/-- Same held actual retained raw link roster, no factor for unselected
links integrated using the exact normalized conditional marginal. -/
theorem originalNativeNearbyRoster944 {I:Type} [Fintype I]
    (y:ℝ) (hy:1 ≤ y) (q r v:I→SU2) (c:I→ℝ)
    (hnear:∀ i,y*originalNativeBondPrice944 (r i*(q i)⁻¹)≤c i)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    Real.exp (-2*∑ i,c i)*(originalNearbyConstant944⁻¹)^(Fintype.card I)*
      (∏ i,originalNativeBondDensity944 (2*y) (r i) (v i))≤
      ∏ i,originalNativeBondDensity944 y (q i) (v i):=by
  have hc:0 < originalNearbyConstant944:=(originalNativeBondDoubleRatio944 y hy hrad).1
  have h(y':ℝ)(i:I)(hy':0≤y') (u:I→SU2):0≤originalNativeBondDensity944 y' (u i) (v i):=
    (originalNativeBondDensityPositive944 y' hy' _ _).le
  have hpt := Finset.prod_le_prod
    (s:=Finset.univ) (f:=fun i=>Real.exp (-2*c i)*originalNearbyConstant944⁻¹*
       originalNativeBondDensity944 (2*y) (r i) (v i))
    (g:=fun i=>originalNativeBondDensity944 y (q i) (v i))
    (fun i _=>mul_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hc.le))
      (h (2*y) i (by linarith) r))
    (fun i _=>originalNativeBondNearbyDensity944 y (c i) hy (q i) (r i) (v i)
      (hnear i) (originalNativeChordTriangle944 (v i) (q i) (r i)) hrad)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum,Finset.prod_const,
    Finset.card_univ] at hpt
  exact hpt

/-- Read arbitrary same nonnegative local word on the actual retained
thermal law. Integrability on these finite compact laws is explicit
and follows for continuous bounded words. No signed history positivity. -/
theorem originalNativeNearbyRead944 {I:Type} [Fintype I]
    (y:ℝ) (hy:1 ≤ y) (q r:I→SU2) (c:I→ℝ)
    (hnear:∀ i,y*originalNativeBondPrice944 (r i*(q i)⁻¹)≤c i)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z)
    (f:(I→SU2)→ℝ) (hp:∀ v,0≤f v)
    (hq:Integrable (fun v=>f v*(∏ i,originalNativeBondDensity944 y (q i) (v i))) (Measure.pi fun _=>gaugeHaar))
    (hr:Integrable (fun v=>f v*(∏ i,originalNativeBondDensity944 (2*y) (r i) (v i))) (Measure.pi fun _=>gaugeHaar)):
    Real.exp (-2*∑ i,c i)*(originalNearbyConstant944⁻¹)^(Fintype.card I)*
      (∫ v,f v*(∏ i,originalNativeBondDensity944 (2*y) (r i) (v i)) ∂(Measure.pi fun _=>gaugeHaar))≤
      ∫ v,f v*(∏ i,originalNativeBondDensity944 y (q i) (v i)) ∂(Measure.pi fun _=>gaugeHaar):=by
  let D:=Real.exp (-2*∑ i,c i)*(originalNearbyConstant944⁻¹)^(Fintype.card I)
  change D*(∫ v,f v*(∏ i,originalNativeBondDensity944 (2*y) (r i) (v i)) ∂(Measure.pi fun _=>gaugeHaar))≤_
  rw [←integral_const_mul]
  refine integral_mono (hr.const_mul D) hq fun v=>?_
  calc
    _=f v*(D*(∏ i,originalNativeBondDensity944 (2*y) (r i) (v i))):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (originalNativeNearbyRoster944 y hy q r v c hnear hrad) (hp v)

#print axioms originalNativeNearbyRoster944
#print axioms originalNativeNearbyRead944
end
end XuGap
