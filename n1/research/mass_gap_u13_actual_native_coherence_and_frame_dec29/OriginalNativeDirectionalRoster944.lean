import XuGap.OriginalNativeDirectionalCircle944
import XuGap.OriginalNativeRawLinkMarginal944
namespace XuGap
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeHaarRight944:Measure.IsMulRightInvariant gaugeHaar:=by
  constructor
  intro g
  let μ:=Measure.map (fun u:SU2=>u*g) XuGap.ActualSU2HaarU01.haar
  letI: IsProbabilityMeasure μ:=isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  letI: Measure.IsMulLeftInvariant μ:=by dsimp [μ];infer_instance
  exact XuGap.ActualSU2HaarU01.haar_unique μ

def originalNativeDirectionalRead944 (q v:SU2):ℝ:=
  originalNativeCos944 (originalNativeDirection944*(v*q⁻¹))

theorem originalNativeDirectionalPredictorMgf944 (y t:ℝ) (hy:0<y) (q:SU2):
    (∫ v:SU2,Real.exp (t*originalNativeDirectionalRead944 q v)*originalNativeBondDensity944 y q v ∂gaugeHaar)≤
      Real.exp (t^2/(2*y)):=by
  let f:=fun u:SU2=>Real.exp (t*originalNativeCos944 (originalNativeDirection944*u))*
    originalNativeBondDensity944 y 1 u
  have e(v:SU2):Real.exp (t*originalNativeDirectionalRead944 q v)*originalNativeBondDensity944 y q v=f (v*q⁻¹):=by
    simp [f,originalNativeDirectionalRead944,originalNativeBondDensity944]
  simp_rw [e]
  letI:=originalNativeHaarRight944
  rw [integral_mul_right_eq_self]
  exact originalNativeDirectionMgf944 y t hy

/-- Exact held-predictor weighted directional mgf on finite true
distinct physical links. Coefficients fixed before the raw draw. -/
theorem originalNativeDirectionalRosterMgf944 {I:Type} [Fintype I]
    (y t:ℝ) (hy:0<y) (q:I→SU2) (a:I→ℝ):
    (∫ v:I→SU2,Real.exp (t*∑ i,a i*originalNativeDirectionalRead944 (q i) (v i))*
        originalRawRosterDensity944 y q v ∂(Measure.pi fun _=>gaugeHaar))≤
      Real.exp (t^2*(∑ i,a i^2)/(2*y)):=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  let f:=fun (i:I) (u:SU2)=>Real.exp (t*a i*originalNativeDirectionalRead944 (q i) u)*
    originalNativeBondDensity944 y (q i) u
  have he(v:I→SU2):
      Real.exp (t*∑ i,a i*originalNativeDirectionalRead944 (q i) (v i))*
        originalRawRosterDensity944 y q v=∏ i,f i (v i):=by
    unfold originalRawRosterDensity944
    rw [Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [f,mul_assoc]
  simp_rw [he]
  change (∫ v:I→SU2,∏ i,f i (v i))≤_
  rw [integral_fintype_prod_eq_prod]
  have hprod:=Finset.prod_le_prod (s:=Finset.univ) (f:=fun i=>∫ u,f i u)
    (g:=fun i=>Real.exp ((t*a i)^2/(2*y)))
    (fun i _=>integral_nonneg fun u=>mul_nonneg (Real.exp_nonneg _)
      (originalNativeBondDensityPositive944 y hy.le _ _).le)
    (fun i _=>originalNativeDirectionalPredictorMgf944 y (t*a i) hy (q i))
  refine hprod.trans_eq ?_
  rw [←Real.exp_sum]
  congr 1
  simp_rw [mul_pow]
  rw [←Finset.sum_div,←Finset.mul_sum]

#print axioms originalNativeHaarRight944
#print axioms originalNativeDirectionalPredictorMgf944
#print axioms originalNativeDirectionalRosterMgf944
end
end XuGap
