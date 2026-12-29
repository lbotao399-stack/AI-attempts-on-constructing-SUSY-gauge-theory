import XuGap.ActualCenterProjectionLimit
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported ENNReal InnerProductSpace
namespace XuGap
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  (μ:Measure X) [Measure.Regular μ] [IsFiniteMeasure μ]
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem actualCenterIndicatorLpNorm (A:Set X) (hA:MeasurableSet A):
    ‖(actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)‖^2=(μ A).toReal:=by
  let g: Lp ℝ 2 μ:=(actualCenterIndicator_memLp μ A hA).toLp (actualCenterIndicator A)
  have hh:=congrArg RCLike.re (L2.inner_def (𝕜:=ℝ) g g)
  rw [←integral_re (L2.integrable_inner _ _),inner_self_eq_norm_sq] at hh
  change ‖g‖^2=_
  rw [hh]
  have hEq:(∫ q,RCLike.re ⟪g q,g q⟫_ℝ ∂μ)=(∫ q,actualCenterIndicator A q ∂μ):=by
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (actualCenterIndicator_memLp μ A hA)] with q hq
    rw [inner_self_eq_norm_sq,show g q=actualCenterIndicator A q from hq]
    by_cases h:q∈A <;> simp [actualCenterIndicator,h]
  rw [hEq]
  simp [actualCenterIndicator,integral_indicator hA,integral_const,measureReal_def]
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
theorem actualCenterProjection_mass (A:Set X) (hA:MeasurableSet A) (i:ℕ):
    ‖actualCenterProjection T hT w hw A (w i)‖^2=(actualCenterScalarMeasure T (w i) A).toReal:=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  let ν:=actualCenterScalarMeasure T (w i)
  letI:Measure.Regular ν:=by dsimp [ν,actualCenterScalarMeasure,RealRMK.rieszMeasure];infer_instance
  letI:IsFiniteMeasure ν:=inferInstance
  have hL:=actualCenterApproxLp T (w i) A hA P.approx (P.L2read i)
  have hnorm (n:ℕ):‖T (actualCenterRealContinuous (P.approx n)) (w i)‖=‖actualCenterRealToLp ν (P.approx n)‖:=by
    rw [actualCenterRealReadNorm]
    exact (Lp.norm_toLp _ _).symm
  have h1:= (P.strong (w i)).norm.pow 2
  have h2:=hL.norm.pow 2
  rw [actualCenterIndicatorLpNorm ν A hA] at h2
  simp_rw [hnorm] at h1
  exact tendsto_nhds_unique h1 h2
#print axioms XuGap.actualCenterIndicatorLpNorm
#print axioms XuGap.actualCenterProjection_mass
end XuGap
