import XuGap.OriginalNativeLipschitzSquare944
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
namespace XuGap
noncomputable section
open MeasureTheory Set
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

/-- Same true native normalized probability, independently copied only
for proof symmetrization. No independence of subsequent actual field
or low-mode variables. -/
theorem originalNativeNoiseSymmetrize944 (y t:ℝ) (hy:0≤y) (f:SU2→ℝ) (hf:Continuous f):
    (∫ u,Real.exp (t*(f u-(∫ v,f v ∂originalNativeNoiseMeasure944 y))) ∂originalNativeNoiseMeasure944 y)≤
      ∫ z:SU2×SU2,Real.cosh (t*(f z.1-f z.2))
        ∂((originalNativeNoiseMeasure944 y).prod (originalNativeNoiseMeasure944 y)):=by
  let μ:=originalNativeNoiseMeasure944 y
  letI:IsProbabilityMeasure μ:=originalNativeNoiseProbability944 y hy
  let a:ℝ:=∫ u,f u ∂μ
  let g:=fun z:SU2×SU2=>Real.exp (t*(f z.1-f z.2))
  let g' := fun z:SU2×SU2=>Real.exp (-(t*(f z.1-f z.2)))
  have hI:Integrable f μ:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgc:Continuous g:=Real.continuous_exp.comp (continuous_const.mul ((hf.comp continuous_fst).sub (hf.comp continuous_snd)))
  have hgc':Continuous g':=Real.continuous_exp.comp ((continuous_const.mul ((hf.comp continuous_fst).sub (hf.comp continuous_snd))).neg)
  have hg:Integrable g (μ.prod μ):=hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg':Integrable g' (μ.prod μ):=hgc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcenter:Integrable (fun u:SU2=>Real.exp (t*(f u-a))) μ:=
    (Real.continuous_exp.comp (continuous_const.mul (hf.sub continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj(u:SU2):Real.exp (t*(f u-a))≤∫ v,g (u,v) ∂μ:=by
    let h:=fun v:SU2=>t*(f u-f v)
    have hInt:Integrable h μ:=(integrable_const _).sub hI |>.const_mul _
    have hex:Integrable (Real.exp ∘ h) μ:=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hf))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have j:=convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun v=>show h v∈univ by simp) hInt hex
    have he:(∫ v,h v ∂μ)=t*(f u-a):=by
      unfold h a
      rw [integral_const_mul,integral_sub (integrable_const _) hI]
      simp
    rw [he] at j
    exact j
  have hs:(∫ z,g' z ∂(μ.prod μ))=∫ z,g z ∂(μ.prod μ):=by
    have he(z:SU2×SU2):g' z=g z.swap:=by unfold g' g; simp only [Prod.fst_swap,Prod.snd_swap]; congr 1;ring
    simp_rw [he]
    exact integral_prod_swap g
  have hC:(∫ z:SU2×SU2,Real.cosh (t*(f z.1-f z.2)) ∂(μ.prod μ))=∫ z,g z ∂(μ.prod μ):=by
    have he(z:SU2×SU2):Real.cosh (t*(f z.1-f z.2))=(g z+g' z)/2:=by rw [Real.cosh_eq]
    simp_rw [he]
    rw [integral_div,integral_add hg hg',hs]
    ring
  change (∫ u,Real.exp (t*(f u-a)) ∂μ)≤_
  rw [hC,integral_prod g hg]
  exact integral_mono hcenter hg.integral_prod_left hj

#print axioms originalNativeNoiseSymmetrize944
end
end XuGap
