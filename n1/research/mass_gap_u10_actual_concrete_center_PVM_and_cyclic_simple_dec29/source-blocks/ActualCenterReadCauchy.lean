import XuGap.ActualCenterRealReadNorm
import XuGap.ActualCenterCommonApprox
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H))
variable (v:H)
local notation "μ" => actualCenterScalarMeasure T v
theorem actualCenterRealReadDist (f g:C_c(X,ℝ)):
    dist (T (actualCenterRealContinuous f) v) (T (actualCenterRealContinuous g) v)=
      (eLpNorm (fun q=>f q-g q) 2 μ).toReal :=by
  rw [dist_eq_norm,←ContinuousLinearMap.sub_apply,←map_sub]
  have he:actualCenterRealContinuous (f-g)=actualCenterRealContinuous f-actualCenterRealContinuous g:=by
    ext x
    simp [actualCenterRealContinuous]
  rw [←he,actualCenterRealReadNorm]
  rfl
theorem actualCenterApproxLp (A:Set X) (hA:MeasurableSet A) (f:ℕ→(C_c(X,ℝ)))
    (hlim:Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ) atTop (𝓝 0)):
    letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    letI:IsFiniteMeasure μ:=inferInstance
    Tendsto (fun n=>actualCenterRealToLp μ (f n)) atTop
      (𝓝 ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))) :=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  rw [tendsto_iff_dist_tendsto_zero]
  have hD(n:ℕ):dist (actualCenterRealToLp μ (f n)) ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))=
    (eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ).toReal:=by
    have hh:edist (actualCenterRealToLp μ (f n)) ((actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A))=
      eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ:=by simp only [actualCenterRealToLp,Lp.edist_toLp_toLp];rfl
    rw [edist_dist] at hh
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using congrArg ENNReal.toReal hh
  have ht:=(ENNReal.tendsto_toReal (a:=0) (by simp)).comp hlim
  simpa only [Function.comp_def,ENNReal.toReal_zero,hD] using ht
theorem actualCenterReadCauchy (A:Set X) (hA:MeasurableSet A) (f:ℕ→(C_c(X,ℝ)))
    (hlim:Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2 μ) atTop (𝓝 0)):
    CauchySeq (fun n=>T (actualCenterRealContinuous (f n)) v):=by
  letI:Measure.Regular μ:=by dsimp [actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  have hL:=actualCenterApproxLp T v A hA f hlim
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.1 hL.cauchySeq ε hε
  refine ⟨N,fun m hm n hn=>?_⟩
  have he:dist (actualCenterRealToLp μ (f m)) (actualCenterRealToLp μ (f n))=
      (eLpNorm (fun q=>f m q-f n q) 2 μ).toReal:=by
    have hh:edist (actualCenterRealToLp μ (f m)) (actualCenterRealToLp μ (f n))=
      eLpNorm (fun q=>f m q-f n q) 2 μ:=by
      simp only [actualCenterRealToLp,Lp.edist_toLp_toLp]
      rfl
    rw [edist_dist] at hh
    have h:=congrArg ENNReal.toReal hh
    simpa only [ENNReal.toReal_ofReal dist_nonneg] using h
  rw [actualCenterRealReadDist T v,←he]
  exact hN m hm n hn
#print axioms XuGap.actualCenterRealReadDist
#print axioms XuGap.actualCenterApproxLp
#print axioms XuGap.actualCenterReadCauchy
end XuGap
