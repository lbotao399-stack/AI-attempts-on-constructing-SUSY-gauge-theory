import XuGap.ActualCenterProjectionUnit
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
theorem actualCenterRealLpDist (v:H) (f g:C_c(X,ℝ)):
    let μ:=actualCenterScalarMeasure T v
    letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
    dist (actualCenterRealToLp μ f) (actualCenterRealToLp μ g)=
      dist (T (actualCenterRealContinuous f) v) (T (actualCenterRealContinuous g) v):=by
  dsimp only
  let μ:=actualCenterScalarMeasure T v
  letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  have he:edist (actualCenterRealToLp μ f) (actualCenterRealToLp μ g)=
      eLpNorm (fun q=>f q-g q) 2 μ:=by
    simp only [actualCenterRealToLp,Lp.edist_toLp_toLp]
    rfl
  rw [edist_dist] at he
  have hh:=congrArg ENNReal.toReal he
  rw [actualCenterRealReadDist T v]
  simpa only [ENNReal.toReal_ofReal dist_nonneg] using hh
theorem actualCenterProjection_unique (A:Set X) (hA:MeasurableSet A)
    (f:ℕ→(C_c(X,ℝ)))
    (hL:∀ i,Tendsto (fun n=>eLpNorm (fun x=>f n x-actualCenterIndicator A x) 2
      (actualCenterScalarMeasure T (w i))) atTop (𝓝 0))
    (B:H→L[ℂ]H) (hB:∀ v,Tendsto (fun n=>T (actualCenterRealContinuous (f n)) v) atTop (𝓝 (B v))):
    B=actualCenterProjection T hT w hw A:=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  apply actualCenterDenseOp_eq w hw
  intro i
  let μ:=actualCenterScalarMeasure T (w i)
  letI:Measure.Regular μ:=by dsimp [μ,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure μ:=inferInstance
  have h1:=actualCenterApproxLp T (w i) A hA f (hL i)
  have h2:=actualCenterApproxLp T (w i) A hA P.approx (P.L2read i)
  have h0:=h1.dist h2
  rw [dist_self] at h0
  simp_rw [actualCenterRealLpDist T (w i)] at h0
  have hb:dist (B (w i)) (P.proj (w i))=0:=
    tendsto_nhds_unique ((hB (w i)).dist (P.strong (w i))) h0
  exact dist_eq_zero.mp hb
#print axioms XuGap.actualCenterRealLpDist
#print axioms XuGap.actualCenterProjection_unique
end XuGap
