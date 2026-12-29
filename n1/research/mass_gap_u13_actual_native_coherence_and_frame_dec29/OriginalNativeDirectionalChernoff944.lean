import XuGap.OriginalNativeDirectionalRoster944
namespace XuGap
noncomputable section
open MeasureTheory Set
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

theorem originalNativeRawDensityContinuous944 {I:Type} [Fintype I] (y:ℝ) (q:I→SU2):
    Continuous (originalRawRosterDensity944 y q):=by
  unfold originalRawRosterDensity944
  apply continuous_finset_prod
  intro i _
  unfold originalNativeBondDensity944
  exact ((originalNativeBondRawContinuous944 y).comp ((continuous_apply i).mul continuous_const)).div_const _

/-- One-sided actual weighted raw probability, no independence of
adaptive later physical observables. MGF must be supplied on this
same compact raw density with earlier-held coefficients. -/
theorem originalNativeRawChernoff944 {I:Type} [Fintype I]
    (y v A:ℝ) (hy:0<y) (hv:0<v) (hA:0≤A) (q:I→SU2)
    (X:(I→SU2)→ℝ) (hX:Continuous X)
    (hmgf:∀ t:ℝ,(∫ u,Real.exp (t*X u)*originalRawRosterDensity944 y q u
      ∂(Measure.pi fun _=>gaugeHaar))≤Real.exp (t^2*v/2)):
    (∫ u in {u:I→SU2 | A≤X u},originalRawRosterDensity944 y q u ∂(Measure.pi fun _=>gaugeHaar))≤
      Real.exp (-(A^2)/(2*v)):=by
  let μ:=Measure.pi fun _ :I=>gaugeHaar
  let S:Set (I→SU2):={u | A≤X u}
  let t:=A/v
  have ht:0≤t:=div_nonneg hA hv.le
  let f:=originalRawRosterDensity944 y q
  let g:=fun u:I→SU2=>Real.exp (t*X u)*f u
  have hf:Continuous f:=originalNativeRawDensityContinuous944 y q
  have hg:Continuous g:=(Real.continuous_exp.comp (continuous_const.mul hX)).mul hf
  have hi:Integrable f μ:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable g μ:=hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm:MeasurableSet S:=measurableSet_le measurable_const hX.measurable
  have hp(u:I→SU2):0≤f u:=Finset.prod_nonneg fun i _=>(originalNativeBondDensityPositive944 y hy.le _ _).le
  have hpt:∀ u∈S,f u≤Real.exp (-t*A)*g u:=by
    intro u hu
    unfold g
    rw [←mul_assoc,←Real.exp_add]
    have he:1≤Real.exp (-t*A+t*X u):=by
      rw [←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have h:=mul_le_mul_of_nonneg_left hu ht
        linarith)
    exact (one_mul (f u)).symm.le.trans (mul_le_mul_of_nonneg_right he (hp u))
  change (∫ u in S,f u ∂μ)≤_
  calc
    _≤∫ u in S,Real.exp (-t*A)*g u ∂μ:=
      setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hm hpt
    _≤∫ u,Real.exp (-t*A)*g u ∂μ:=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun u=>mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) (hp u)))
        (hj.const_mul _)
    _=Real.exp (-t*A)*(∫ u,g u ∂μ):=integral_const_mul _ _
    _≤Real.exp (-t*A)*Real.exp (t^2*v/2):=mul_le_mul_of_nonneg_left (hmgf t) (Real.exp_nonneg _)
    _=_:=by rw [←Real.exp_add];congr 1;unfold t;field_simp [hv.ne'];ring

#print axioms originalNativeRawDensityContinuous944
#print axioms originalNativeRawChernoff944
end
end XuGap
