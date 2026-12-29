import XuGap.OriginalNativeBondTailRadial944
import XuGap.OriginalNativeRawLinkMarginal944

/-! Actual finite distinct raw compact link roster: exact exponential
moment of total original chord action. All predictors held before
fresh Haar draw. No onsite volume loss and no interacting weight
factorization. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
noncomputable section

theorem originalNativeBondTiltPoint944 (y:ℝ) (hy:0≤y) (q u:SU2):
    Real.exp ((y/2)*originalNativeBondPrice944 (u*q⁻¹))*
      originalNativeBondDensity944 y q u =
      (originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)*
        originalNativeBondDensity944 (y/2) q u := by
  have h0:=originalNativeBondZPositive944 y hy
  have h1:=originalNativeBondZPositive944 (y/2) (by positivity)
  unfold originalNativeBondDensity944 originalNativeBondRaw944
  rw [←mul_div_assoc,←Real.exp_add]
  have h : y/2*originalNativeBondPrice944 (u*q⁻¹)+ -y*originalNativeBondPrice944 (u*q⁻¹)=
      -(y/2)*originalNativeBondPrice944 (u*q⁻¹):=by ring
  rw [h]
  field_simp [h0.ne',h1.ne'];ring

theorem originalNativeBondAggregateTilt944 {K:Type*} [Fintype K]
    (y:ℝ) (hy:0≤y) (Q V:K→SU2) :
    Real.exp ((y/2)*(∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹)))*
      originalRawRosterDensity944 y Q V =
    (originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)^Fintype.card K *
      originalRawRosterDensity944 (y/2) Q V := by
  unfold originalRawRosterDensity944
  rw [Finset.mul_sum,Real.exp_sum,←Finset.prod_mul_distrib]
  simp_rw [originalNativeBondTiltPoint944 y hy]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem originalNativeBondAggregateMoment944 {K:Type*} [Fintype K]
    (y:ℝ) (hy:0≤y) (Q:K→SU2) :
    (∫ V:K→SU2,Real.exp ((y/2)*(∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹)))*
      originalRawRosterDensity944 y Q V ∂(Measure.pi fun _ :K=>gaugeHaar)) =
    (originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)^Fintype.card K := by
  simp_rw [originalNativeBondAggregateTilt944 y hy]
  rw [integral_const_mul,originalRawRosterUnit944 (y/2) (by positivity) Q,mul_one]

theorem originalNativeBondAggregatePointTail944 {K:Type*} [Fintype K]
    (y A:ℝ) (hy:0≤y) (Q V:K→SU2)
    (hA:A≤∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹)) :
    originalRawRosterDensity944 y Q V ≤
      Real.exp (-y*A/2)*
      ((originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)^Fintype.card K *
        originalRawRosterDensity944 (y/2) Q V) := by
  rw [←originalNativeBondAggregateTilt944 y hy]
  have hp:0≤originalRawRosterDensity944 y Q V:=
    Finset.prod_nonneg fun k _=>(originalNativeBondDensityPositive944 y hy (Q k) (V k)).le
  rw [←mul_assoc,←Real.exp_add]
  have he:1≤Real.exp (-y*A/2+y/2*(∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹))):=by
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left hA hy
    linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right he hp

theorem originalNativeBondAggregateTail944 {K:Type*} [Fintype K]
    (y A:ℝ) (hy:0≤y) (Q:K→SU2):
    (∫ V in {V:K→SU2 | A≤∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹)},
      originalRawRosterDensity944 y Q V ∂(Measure.pi fun _ :K=>gaugeHaar)) ≤
    Real.exp (-y*A/2)*(originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)^Fintype.card K := by
  let μ:=Measure.pi fun _ :K=>gaugeHaar
  let S:Set (K→SU2):={V | A≤∑ k,originalNativeBondPrice944 (V k*(Q k)⁻¹)}
  let B:=Real.exp (-y*A/2)*(originalNativeBondZ944 (y/2)/originalNativeBondZ944 y)^Fintype.card K
  have hB:0≤B:=mul_nonneg (Real.exp_nonneg _) (pow_nonneg (div_nonneg
    (originalNativeBondZPositive944 (y/2) (by positivity)).le
    (originalNativeBondZPositive944 y hy).le) _)
  have hc(z:ℝ):Continuous (originalRawRosterDensity944 z Q):=by
    unfold originalRawRosterDensity944
    apply continuous_finset_prod
    intro k _
    unfold originalNativeBondDensity944
    exact ((originalNativeBondRawContinuous944 z).comp ((continuous_apply k).mul continuous_const)).div_const _
  have hi:Integrable (originalRawRosterDensity944 y Q) μ:=
    (hc y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj:Integrable (originalRawRosterDensity944 (y/2) Q) μ:=
    (hc (y/2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm:MeasurableSet S:=by
    apply measurableSet_le measurable_const
    apply Finset.measurable_sum
    intro k _
    exact originalNativeBondPriceContinuous944.measurable.comp
      ((measurable_pi_apply k).mul measurable_const)
  have hpt:∀ V∈S,originalRawRosterDensity944 y Q V≤
      B*originalRawRosterDensity944 (y/2) Q V:=by
    intro V hV
    have h:=originalNativeBondAggregatePointTail944 y A hy Q V hV
    unfold B
    simpa only [←mul_assoc] using h
  calc
    _≤∫ V in S,B*originalRawRosterDensity944 (y/2) Q V ∂μ:=
      setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hm hpt
    _≤∫ V:K→SU2,B*originalRawRosterDensity944 (y/2) Q V ∂μ:=
      integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun V=>mul_nonneg hB (Finset.prod_nonneg fun k _=>
          (originalNativeBondDensityPositive944 (y/2) (by positivity) (Q k) (V k)).le))
        (hj.const_mul _)
    _=_:=by rw [integral_const_mul,originalRawRosterUnit944 (y/2) (by positivity) Q,mul_one]

#print axioms originalNativeBondTiltPoint944
#print axioms originalNativeBondAggregateTilt944
#print axioms originalNativeBondAggregateMoment944
#print axioms originalNativeBondAggregatePointTail944
#print axioms originalNativeBondAggregateTail944
end
end XuGap
