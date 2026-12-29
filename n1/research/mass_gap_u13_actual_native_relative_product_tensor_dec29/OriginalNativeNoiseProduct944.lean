import XuGap.OriginalNativeLipschitzMgf944
import XuGap.OriginalNativeDirectionalChernoff944

namespace XuGap
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

/-- Actual native normalized independent compact factors on the exact
finite raw link product. May vary deterministic temperature per link. -/
def originalNativeProductMeasure944 {I:Type} [Fintype I] (y:I→ℝ):Measure (I→SU2):=
  Measure.pi (fun i=>originalNativeNoiseMeasure944 (y i))

def originalNativeRelativeDensity944 {I:Type} [Fintype I] (y:I→ℝ) (u:I→SU2):ℝ:=
  ∏ i,originalNativeBondDensity944 (y i) 1 (u i)

theorem originalNativeProductDensity944 {I:Type} [Fintype I] (y:I→ℝ) (hy:∀ i,0≤y i):
    originalNativeProductMeasure944 y=
      (Measure.pi fun _ :I=>gaugeHaar).withDensity
        (fun u=>ENNReal.ofReal (originalNativeRelativeDensity944 y u)):=by
  letI(i:I):IsProbabilityMeasure (originalNativeNoiseMeasure944 (y i)):=
    originalNativeNoiseProbability944 (y i) (hy i)
  let μ:=Measure.pi fun _ :I=>gaugeHaar
  let R:=originalNativeRelativeDensity944 y
  have hR:Continuous R:=by
    unfold R originalNativeRelativeDensity944
    exact continuous_finset_prod _ fun i _=>(originalNativeIdentityDensityContinuous944 (y i)).comp (continuous_apply i)
  have hRi:Integrable R μ:=hR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRp(u:I→SU2):0≤R u:=Finset.prod_nonneg fun i _=>(originalNativeBondDensityPositive944 (y i) (hy i) 1 (u i)).le
  unfold originalNativeProductMeasure944
  apply Measure.pi_eq
  intro P hP
  change (μ.withDensity (fun u=>ENNReal.ofReal (R u))) (Set.pi univ P)=_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hP)]
  rw [←ofReal_integral_eq_lintegral_ofReal hRi.integrableOn (Filter.Eventually.of_forall hRp)]
  have hE(u:I→SU2):(Set.pi univ P).indicator R u=
      ∏ i,(P i).indicator (originalNativeBondDensity944 (y i) 1) (u i):=by
    by_cases h:∀ i,u i∈P i
    · have hh:u∈Set.pi univ P:=fun i _=>h i
      rw [Set.indicator_of_mem hh]
      unfold R originalNativeRelativeDensity944
      apply Finset.prod_congr rfl
      intro i _
      rw [Set.indicator_of_mem (h i)]
    · push_neg at h
      obtain ⟨i,hi⟩:=h
      have hh:u∉Set.pi univ P:=fun he=>hi (he i (mem_univ _))
      rw [Set.indicator_of_not_mem hh]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)
  rw [←integral_indicator (MeasurableSet.univ_pi hP)]
  simp_rw [hE]
  letI:MeasureSpace SU2:={toMeasurableSpace:=inferInstance,volume:=gaugeHaar}
  letI:IsProbabilityMeasure (volume:Measure SU2):=by change IsProbabilityMeasure gaugeHaar;infer_instance
  change ENNReal.ofReal (∫ u:I→SU2,∏ i,(P i).indicator (originalNativeBondDensity944 (y i) 1) (u i))=_
  rw [integral_fintype_prod_eq_prod]
  have hn(i:I):0≤∫ u,(P i).indicator (originalNativeBondDensity944 (y i) 1) u:=by
    apply integral_nonneg
    intro u
    by_cases hu:u∈P i
    · rw [Set.indicator_of_mem hu]
      exact (originalNativeBondDensityPositive944 (y i) (hy i) 1 u).le
    · simp [Set.indicator_of_not_mem hu]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _=>hn i)]
  apply Finset.prod_congr rfl
  intro i _
  change ENNReal.ofReal (∫ u,(P i).indicator (originalNativeBondDensity944 (y i) 1) u ∂gaugeHaar)=_
  rw [integral_indicator (hP i)]
  unfold originalNativeNoiseMeasure944
  rw [withDensity_apply _ (hP i)]
  exact ofReal_integral_eq_lintegral_ofReal
    ((originalNativeIdentityDensityContinuous944 (y i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    (Filter.Eventually.of_forall fun u=>(originalNativeBondDensityPositive944 (y i) (hy i) 1 u).le)

#print axioms originalNativeProductDensity944
end
end XuGap
