import XuGap.OriginalNativeDirectionalOddCut944
import XuGap.OriginalNativeDirectionalChernoff944

namespace XuGap
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeOddCutPredictorMgf944 (y t C:ℝ) (hy:0<y) (hC:0≤C)
    (q:SU2) (g:SU2→ℝ) (hg:Continuous g) (hodd:∀ u,g u⁻¹= -g u)
    (hbound:∀ u,|g u|≤C*|originalNativeCos944 (originalNativeDirection944*u)|):
    (∫ v:SU2,Real.exp (t*g (v*q⁻¹))*originalNativeBondDensity944 y q v ∂gaugeHaar)≤
      Real.exp ((C*t)^2/(2*y)):=by
  let f:=fun u:SU2=>Real.exp (t*g u)*originalNativeBondDensity944 y 1 u
  have e(v:SU2):Real.exp (t*g (v*q⁻¹))*originalNativeBondDensity944 y q v=f (v*q⁻¹):=by
    simp [f,originalNativeBondDensity944]
  simp_rw [e]
  letI:=originalNativeHaarRight944
  rw [integral_mul_right_eq_self]
  exact originalNativeOddCutMgf944 y t C hy hC g hg hodd hbound

def originalNativeOddRosterRead944 {I:Type} [Fintype I] (q:I→SU2)
    (a:I→ℝ) (g:I→SU2→ℝ) (v:I→SU2):ℝ:=∑ i,a i*g i (v i*(q i)⁻¹)

theorem originalNativeOddRosterMgf944 {I:Type} [Fintype I]
    (y t C:ℝ) (hy:0<y) (hC:0≤C) (q:I→SU2) (a:I→ℝ)
    (g:I→SU2→ℝ) (hg:∀ i,Continuous (g i)) (hodd:∀ i u,g i u⁻¹= -g i u)
    (hbound:∀ i u,|g i u|≤C*|originalNativeCos944 (originalNativeDirection944*u)|):
    (∫ v:I→SU2,Real.exp (t*originalNativeOddRosterRead944 q a g v)*
        originalRawRosterDensity944 y q v ∂(Measure.pi fun _=>gaugeHaar))≤
      Real.exp (t^2*(C^2*(∑ i,a i^2)/y)/2):=by
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  let f:=fun (i:I) (u:SU2)=>Real.exp (t*a i*g i (u*(q i)⁻¹))*originalNativeBondDensity944 y (q i) u
  have he(v:I→SU2):
      Real.exp (t*originalNativeOddRosterRead944 q a g v)*originalRawRosterDensity944 y q v=∏ i,f i (v i):=by
    unfold originalNativeOddRosterRead944 originalRawRosterDensity944
    rw [Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [f,mul_assoc]
  simp_rw [he]
  change (∫ v:I→SU2,∏ i,f i (v i))≤_
  rw [integral_fintype_prod_eq_prod]
  have hprod:=Finset.prod_le_prod (s:=Finset.univ) (f:=fun i=>∫ u,f i u)
    (g:=fun i=>Real.exp ((C*(t*a i))^2/(2*y)))
    (fun i _=>integral_nonneg fun u=>mul_nonneg (Real.exp_nonneg _)
      (originalNativeBondDensityPositive944 y hy.le _ _).le)
    (fun i _=>originalNativeOddCutPredictorMgf944 y (t*a i) C hy hC (q i) (g i) (hg i) (hodd i) (hbound i))
  refine hprod.trans_eq ?_
  rw [←Real.exp_sum]
  congr 1
  simp_rw [mul_pow,←mul_assoc]
  rw [←Finset.sum_div,←Finset.mul_sum]
  field_simp [hy.ne'];ring

/-- Actual full retained odd-cut raw coherence: fixed before draw,
bound has variance C² Σ a_i² / y, not an O(1) per-link price. -/
theorem originalNativeOddRosterTail944 {I:Type} [Fintype I]
    (y A C:ℝ) (hy:0<y) (hA:0≤A) (hC:0<C) (q:I→SU2) (a:I→ℝ)
    (ha:0<∑ i,a i^2)
    (g:I→SU2→ℝ) (hg:∀ i,Continuous (g i)) (hodd:∀ i u,g i u⁻¹= -g i u)
    (hbound:∀ i u,|g i u|≤C*|originalNativeCos944 (originalNativeDirection944*u)|):
    (∫ u in {u:I→SU2 | A≤originalNativeOddRosterRead944 q a g u},originalRawRosterDensity944 y q u
      ∂(Measure.pi fun _=>gaugeHaar))≤Real.exp (-(A^2)/(2*(C^2*(∑ i,a i^2)/y))):=by
  apply originalNativeRawChernoff944 y (C^2*(∑ i,a i^2)/y) A hy (by positivity) hA q
  · unfold originalNativeOddRosterRead944
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((hg i).comp ((continuous_apply i).mul continuous_const))
  · intro t
    exact originalNativeOddRosterMgf944 y t C hy hC.le q a g hg hodd hbound

#print axioms originalNativeOddCutPredictorMgf944
#print axioms originalNativeOddRosterMgf944
#print axioms originalNativeOddRosterTail944
end
end XuGap
