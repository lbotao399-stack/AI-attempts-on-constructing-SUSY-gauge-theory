import XuGap.OriginalNativeDirectionalTiltKernel944
import XuGap.OriginalNativeDirectionalConjugate944

namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeTiltRotorPrice944 (y t:ℝ) (hy:0<y):
    originalNativeBondPrice944 (originalNativeTiltCircle944 y t hy)⁻¹≤t^2/(2*y^2):=by
  let D:=originalNativeTiltCircle944 y t hy
  let h:=originalNativeTiltTemperature944 y t
  have hh:0<h:=Real.sqrt_pos.2 (by positivity)
  have hs:h^2=y^2+t^2:=Real.sq_sqrt (by positivity)
  have hyh:y≤h:=by nlinarith [sq_nonneg (h-y)]
  have hb:h-y≤t^2/(2*y):=by
    apply (le_div_iff₀ (by positivity:0<2*y)).mpr
    nlinarith [sq_nonneg (h-y)]
  have e:=originalNativeCosTilt944 y t h originalNativeDirection944 D 1
    (originalNativeTiltCircleRead944 y t hy)
  have hOne:originalNativeCos944 (1:SU2)=1:=by
    unfold originalNativeCos944 XuGap.ActualFiniteSU2OverlapU01.traceReal XuGap.ActualFiniteSU2OverlapU01.fundamental
      XuGap.ActualSU2HaarU01.mat
    norm_num [Matrix.trace,Fin.sum_univ_two]
  have hJ:originalNativeCos944 originalNativeDirection944=0:=by
    unfold originalNativeCos944 originalNativeDirection944 XuGap.ActualFiniteSU2OverlapU01.traceReal
    rw [originalNativeCircleRead944]
    simp [originalNativeDiagonal944,Matrix.trace,Fin.sum_univ_two,Complex.conj_I]
  simp only [mul_one,hOne,hJ,mul_zero,add_zero] at e
  rw [originalNativeBondPriceInv944,originalNativeCosPrice944]
  have hc:originalNativeCos944 D=y/h:=(eq_div_iff hh.ne').2 (by linarith)
  rw [hc]
  calc
    _=(h-y)/h:=by field_simp [hh.ne']
    _≤(t^2/(2*y))/h:=div_le_div_of_nonneg_right hb hh.le
    _≤(t^2/(2*y))/y:=div_le_div_of_nonneg_left (by positivity) hy hyh
    _=_:=by rw [div_div,mul_assoc,←pow_two]

theorem originalNativeTiltRosterFactor944 {I:Type} [Fintype I]
    (y t:ℝ) (hy:0<y) (a:I→ℝ):
    0<(∏ i,originalNativeTiltFactor944 y (t*a i)) ∧
      (∏ i,originalNativeTiltFactor944 y (t*a i))≤Real.exp (t^2*(∑ i,a i^2)/(2*y)):=by
  have H(i:I):=originalNativeTiltFactorBound944 y (t*a i) hy
  refine ⟨Finset.prod_pos (fun i _=>(H i).1),?_⟩
  refine (Finset.prod_le_prod (fun i _=>(H i).1.le) (fun i _=>(H i).2)).trans_eq ?_
  rw [←Real.exp_sum]
  congr 1
  simp_rw [mul_pow]
  rw [←Finset.sum_div,←Finset.mul_sum]

/-- Exact full native physical observable (including signs) under
local exponential factorization. A new source estimate must use
this same read under the modified normalized raw predictors. -/
theorem originalNativeTiltRead944 {I:Type} [Fintype I]
    (y t:ℝ) (hy:0<y) (q:I→SU2) (a:I→ℝ) (f:(I→SU2)→ℝ):
    (∫ v, f v*(Real.exp (t*∑ i,a i*originalNativeDirectionalRead944 (q i) (v i))*
       originalRawRosterDensity944 y q v) ∂(Measure.pi fun _=>gaugeHaar))=
       (∏ i,originalNativeTiltFactor944 y (t*a i))*
        ∫ v,f v*originalNativeTiltRosterKernel944 y t hy q a v ∂(Measure.pi fun _=>gaugeHaar):=by
  simp_rw [originalNativeTiltRosterIdentity944 y t hy q a]
  have he(v:I→SU2):f v*((∏ i,originalNativeTiltFactor944 y (t*a i))*
      originalNativeTiltRosterKernel944 y t hy q a v)=
      (∏ i,originalNativeTiltFactor944 y (t*a i))*(f v*originalNativeTiltRosterKernel944 y t hy q a v):=by ring
  simp_rw [he]
  rw [integral_const_mul]

#print axioms originalNativeTiltRotorPrice944
#print axioms originalNativeTiltRosterFactor944
#print axioms originalNativeTiltRead944
end
end XuGap
