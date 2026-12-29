import XuGap.OriginalNativeLipschitzMgf944
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace XuGap
noncomputable section
open MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
set_option maxHeartbeats 1500000

variable {X:Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [FirstCountableTopology X] [LocallyCompactSpace X]

def originalNativeConditionalAverage944 (y:ℝ) (f:SU2×X→ℝ) (x:X):ℝ:=
  ∫ u,f (u,x) ∂originalNativeNoiseMeasure944 y

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem originalNativeConditionalAverageContinuous944 (y:ℝ) (hy:0≤y)
    (f:SU2×X→ℝ) (hf:Continuous f):
    Continuous (originalNativeConditionalAverage944 y f):=by
  letI:=originalNativeNoiseProbability944 y hy
  have hc:Continuous (Function.uncurry (fun (x:X) (u:SU2)=>f (u,x))):=
    hf.comp (continuous_snd.prodMk continuous_fst)
  simpa [originalNativeConditionalAverage944] using
    continuous_parametric_integral_of_continuous (μ:=originalNativeNoiseMeasure944 y) hc isCompact_univ

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] in
/-- Averaging one actual native raw coordinate keeps the uniform
modulus with respect to other coordinates (no averaging learned
future conditional laws). -/
theorem originalNativeConditionalAverageLipschitz944 (y:ℝ) (hy:0≤y)
    (f:SU2×X→ℝ) (hf:Continuous f) (x x':X) (D:ℝ)
    (h:∀ u:SU2,|f (u,x)-f (u,x')|≤D):
    |originalNativeConditionalAverage944 y f x-originalNativeConditionalAverage944 y f x'|≤D:=by
  let μ:=originalNativeNoiseMeasure944 y
  letI:IsProbabilityMeasure μ:=originalNativeNoiseProbability944 y hy
  have hi(a:X):Integrable (fun u:SU2=>f (u,a)) μ:=
    (hf.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold originalNativeConditionalAverage944
  change |(∫ u,f (u,x) ∂μ)-(∫ u,f (u,x') ∂μ)|≤_
  rw [←integral_sub (hi x) (hi x'),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hn:Integrable (fun u=>‖f (u,x)-f (u,x')‖) μ:=((hi x).sub (hi x')).norm
  have h' := integral_mono hn (integrable_const D) (fun u=>by simpa [Real.norm_eq_abs] using h u)
  simpa using h'

/-- One exact tensor/conditional-average step of the Doob bounded
differences mgf under independent actual relative native draws. The
remaining product measure can contain heterogeneous fixed rates. -/
theorem originalNativeLipschitzTensorStep944 (ν:Measure X) [IsProbabilityMeasure ν]
    (y t L A:ℝ) (hy:2≤y) (hL:0<L)
    (f:SU2×X→ℝ) (hf:Continuous f)
    (hLip:∀ x u v,(f (u,x)-f (v,x))^2≤L^2*originalNativeBondPrice944 (u*v⁻¹))
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z)
    (hG:(∫ x,Real.exp (t*(originalNativeConditionalAverage944 y f x-
      (∫ x',originalNativeConditionalAverage944 y f x' ∂ν))) ∂ν)≤Real.exp A):
    (∫ z,Real.exp (t*(f z-∫ z',f z' ∂((originalNativeNoiseMeasure944 y).prod ν)))
       ∂((originalNativeNoiseMeasure944 y).prod ν))≤
      Real.exp (A+2*originalNearbyConstant944^2*L^2*t^2/y):=by
  let μ:=originalNativeNoiseMeasure944 y
  have hy0:0≤y:=by linarith
  letI:IsProbabilityMeasure μ:=originalNativeNoiseProbability944 y hy0
  let G:=originalNativeConditionalAverage944 y f
  have hGc:Continuous G:=originalNativeConditionalAverageContinuous944 y hy0 f hf
  let a:ℝ:=∫ x,G x ∂ν
  have hi:Integrable f (μ.prod ν):=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he:(∫ z,f z ∂(μ.prod ν))=a:=integral_prod_symm f hi
  let H:=fun z:SU2×X=>Real.exp (t*(f z-a))
  have hHi:Integrable H (μ.prod ν):=
    (Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let D:=2*originalNearbyConstant944^2*L^2*t^2/y
  have hpt(x:X):(∫ u,H (u,x) ∂μ)≤Real.exp (t*(G x-a))*Real.exp D:=by
    have hU:Continuous (fun u:SU2=>f (u,x)):=hf.comp (continuous_id.prodMk continuous_const)
    have h:=originalNativeLipschitzMgf944 y t L hy hL (fun u=>f (u,x)) hU (hLip x) hrad
    have hEq(u:SU2):H (u,x)=Real.exp (t*(G x-a))*Real.exp (t*(f (u,x)-G x)):=by
      unfold H;rw [←Real.exp_add];congr 1;ring
    simp_rw [hEq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
  have hi2:Integrable (fun x=>Real.exp (t*(G x-a))*Real.exp D) ν:=
    ((Real.continuous_exp.comp (continuous_const.mul (hGc.sub continuous_const))).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z,Real.exp (t*(f z-∫ z',f z' ∂(μ.prod ν))) ∂(μ.prod ν))≤_
  rw [he]
  change (∫ z,H z ∂(μ.prod ν))≤_
  rw [integral_prod_symm H hHi]
  refine (integral_mono hHi.integral_prod_right hi2 hpt).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right hG (Real.exp_nonneg _)).trans_eq (by rw [←Real.exp_add])

#print axioms originalNativeConditionalAverageContinuous944
#print axioms originalNativeConditionalAverageLipschitz944
#print axioms originalNativeLipschitzTensorStep944
end
end XuGap
