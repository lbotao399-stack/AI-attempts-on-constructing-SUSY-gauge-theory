import XuGap.ActualCenterProjectionLimit
import XuGap.ActualCommonGraphWeakLimit
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable {H X ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w)
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (hGraph:∀ f:C(X,ℂ),GraphComm S.resolution.dense (F.fields univ) (T f))
include hGraph in
theorem actualCenterProjection_graph (A:Set X) (hA:MeasurableSet A):
    GraphComm S.resolution.dense (F.fields univ) (actualCenterProjection T hT w hw A):=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  apply actualCommonGraph_weakLimit (l:=atTop) (fun n=>T (actualCenterRealContinuous (P.approx n))) P.proj ?_ (fun n=>hGraph _)
  intro u v
  exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp (P.strong v)
theorem actualCenterProjection_adjoint (A:Set X) (hA:MeasurableSet A):
    ContinuousLinearMap.adjoint (actualCenterProjection T hT w hw A)=actualCenterProjection T hT w hw A:=by
  rw [actualCenterProjection_read T hT w hw A hA]
  let P:=actualCenterProjectionData T hT w hw A hA
  have hSelf (n:ℕ):ContinuousLinearMap.adjoint (T (actualCenterRealContinuous (P.approx n)))=
    T (actualCenterRealContinuous (P.approx n)):=by
    rw [←ContinuousLinearMap.star_eq_adjoint,←map_star,actualCenterRealContinuous_star]
  ext u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1: Tendsto (fun n=>⟪u,T (actualCenterRealContinuous (P.approx n)) v⟫_ℂ) atTop (𝓝 ⟪u,P.proj v⟫_ℂ):=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp (P.strong v)
  have h2: Tendsto (fun n=>⟪T (actualCenterRealContinuous (P.approx n)) u,v⟫_ℂ) atTop (𝓝 ⟪P.proj u,v⟫_ℂ):=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp (P.strong u)
  apply tendsto_nhds_unique h1
  refine h2.congr fun n=>?_
  calc
    ⟪T (actualCenterRealContinuous (P.approx n)) u,v⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (T (actualCenterRealContinuous (P.approx n))) u,v⟫_ℂ := by rw [hSelf n]
    _ = _ := ContinuousLinearMap.adjoint_inner_left _ _ _
#print axioms XuGap.actualCenterProjection_graph
#print axioms XuGap.actualCenterProjection_adjoint
end XuGap
