import XuGap.OriginalNativeDirectionalRoster944
import XuGap.OriginalNativeBondCovariance944

/-! Exact occurrence-local exponential change of law on actual native
raw bond. Retain same physical v and later full observable. No signed
normalization estimate. -/
namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

def originalNativeTiltTemperature944 (y t:ℝ):ℝ:=Real.sqrt (y^2+t^2)
def originalNativeTiltFactor944 (y t:ℝ):ℝ:=
  Real.exp (originalNativeTiltTemperature944 y t-y)*
    originalNativeBondZ944 (originalNativeTiltTemperature944 y t)/originalNativeBondZ944 y

theorem originalNativeDirectionalTiltKernel944 (y t:ℝ) (hy:0<y) (q v:SU2):
    Real.exp (t*originalNativeDirectionalRead944 q v)*originalNativeBondDensity944 y q v=
      originalNativeTiltFactor944 y t*
        originalNativeBondDensity944 (originalNativeTiltTemperature944 y t)
          ((originalNativeTiltCircle944 y t hy)⁻¹*q) v:=by
  let h:=originalNativeTiltTemperature944 y t
  let D:=originalNativeTiltCircle944 y t hy
  have hh:0<h:=Real.sqrt_pos.2 (by positivity)
  have hZ:=originalNativeBondZPositive944 y hy.le
  have hW:=originalNativeBondZPositive944 h hh.le
  have e:=originalNativeCosTilt944 y t h originalNativeDirection944 D (v*q⁻¹)
    (originalNativeTiltCircleRead944 y t hy)
  have hp:originalNativeBondPrice944 (v*(D⁻¹*q)⁻¹)=originalNativeBondPrice944 (D*(v*q⁻¹)):=by
    rw [show v*(D⁻¹*q)⁻¹=(v*q⁻¹)*D by group,originalNativeBondPriceCyclic944]
  unfold originalNativeDirectionalRead944 originalNativeTiltFactor944
  change Real.exp (t*originalNativeCos944 (originalNativeDirection944*(v*q⁻¹)))*
    originalNativeBondDensity944 y q v= (Real.exp (h-y)*originalNativeBondZ944 h/originalNativeBondZ944 y)*
      originalNativeBondDensity944 h (D⁻¹*q) v
  unfold originalNativeBondDensity944 originalNativeBondRaw944
  rw [hp]
  have he:Real.exp (t*originalNativeCos944 (originalNativeDirection944*(v*q⁻¹)))*
      Real.exp (-y*originalNativeBondPrice944 (v*q⁻¹))=
      Real.exp (h-y)*Real.exp (-h*originalNativeBondPrice944 (D*(v*q⁻¹))):=by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    simp_rw [originalNativeCosPrice944]
    linarith
  rw [←mul_div_assoc,he]
  field_simp [hZ.ne',hW.ne']
  ring

theorem originalNativeTiltFactorBound944 (y t:ℝ) (hy:0<y):
    0<originalNativeTiltFactor944 y t ∧ originalNativeTiltFactor944 y t≤Real.exp (t^2/(2*y)):=by
  let h:=originalNativeTiltTemperature944 y t
  have hh:0<h:=Real.sqrt_pos.2 (by positivity)
  have hs:h^2=y^2+t^2:=Real.sq_sqrt (by positivity)
  have hyh:y≤h:=by nlinarith [sq_nonneg (h-y)]
  have hZ:=originalNativeBondZPositive944 y hy.le
  have hW:=originalNativeBondZPositive944 h hh.le
  have hb:h-y≤t^2/(2*y):=by
    apply (le_div_iff₀ (by positivity:0<2*y)).mpr
    nlinarith [sq_nonneg (h-y)]
  change 0<Real.exp (h-y)*originalNativeBondZ944 h/originalNativeBondZ944 y ∧
    Real.exp (h-y)*originalNativeBondZ944 h/originalNativeBondZ944 y≤_
  refine ⟨div_pos (mul_pos (Real.exp_pos _) hW) hZ,?_⟩
  calc
    _≤Real.exp (h-y)*originalNativeBondZ944 y/originalNativeBondZ944 y:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (originalNativeZMono944 y h hyh) (Real.exp_nonneg _)) hZ.le
    _=Real.exp (h-y):=by field_simp [hZ.ne']
    _≤_:=Real.exp_le_exp.mpr hb

def originalNativeTiltRosterKernel944 {I:Type} [Fintype I]
    (y t:ℝ) (hy:0<y) (q:I→SU2) (a:I→ℝ) (v:I→SU2):ℝ:=
  ∏ i,originalNativeBondDensity944 (originalNativeTiltTemperature944 y (t*a i))
    ((originalNativeTiltCircle944 y (t*a i) hy)⁻¹*q i) (v i)

theorem originalNativeTiltRosterUnit944 {I:Type} [Fintype I]
    (y t:ℝ) (hy:0<y) (q:I→SU2) (a:I→ℝ):
    (∫ v,originalNativeTiltRosterKernel944 y t hy q a v ∂(Measure.pi fun _=>gaugeHaar))=1:=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  unfold originalNativeTiltRosterKernel944
  change (∫ v:I→SU2,∏ i,originalNativeBondDensity944 _ _ (v i))=1
  rw [integral_fintype_prod_eq_prod]
  apply Finset.prod_eq_one
  intro i _
  exact originalNativeBondUnit944 _ (Real.sqrt_nonneg _) _

theorem originalNativeTiltRosterIdentity944 {I:Type} [Fintype I]
    (y t:ℝ) (hy:0<y) (q:I→SU2) (a:I→ℝ) (v:I→SU2):
    Real.exp (t*∑ i,a i*originalNativeDirectionalRead944 (q i) (v i))*originalRawRosterDensity944 y q v=
      (∏ i,originalNativeTiltFactor944 y (t*a i))*originalNativeTiltRosterKernel944 y t hy q a v:=by
  unfold originalRawRosterDensity944 originalNativeTiltRosterKernel944
  rw [Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←mul_assoc]
  exact originalNativeDirectionalTiltKernel944 y (t*a i) hy (q i) (v i)

#print axioms originalNativeDirectionalTiltKernel944
#print axioms originalNativeTiltFactorBound944
#print axioms originalNativeTiltRosterUnit944
#print axioms originalNativeTiltRosterIdentity944
end
end XuGap
