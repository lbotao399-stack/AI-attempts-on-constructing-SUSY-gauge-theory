import XuGap.ActualCenterPointTransport
import XuGap.ActualRefinedPairVacuum
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H}
 (F G:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (A:LorentzAction S L) (a:L) (τ:ℝ) (ha:A.momentum a=rapidityMap actualLongitudinalAxis τ)
 (c:ℂ)
 (hEigen:∀ x u v,F.read x u v=c*G.read (A.position a x) (A.transform a u) (A.transform a v))
 (b:ContDiffBump (0:ℝ))
 (D:Module.End ℂ S.resolution.smooth)
 (hRead:∀ y:Spatial,∀ u v:S.resolution.smooth,
    ⟪(u:H),(actualSpatialOdd S D y v:H)⟫_ℂ=
      ∫ t:ℝ,(b.normed volume t:ℂ)*G.read (t • axis 0+spaceVector y) u v)
include hTranslate ha hEigen hRead in
theorem actualCenterBoostPoint_time_matrix (E:ℝ) (hE:0≤E) (y:Spatial) (u v:H):
    ⟪u,timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))
      (physicalPoint F E ((A.position a).symm (spaceVector y))) v⟫_ℂ=
      c*⟪(A.transform a ((S.input E).includeBand u):H),
        (actualSpatialOdd S D y (A.transform a ((S.input E).includeBand v)):H)⟫_ℂ:=by
  let U:=A.transform a ((S.input E).includeBand u)
  let V:=A.transform a ((S.input E).includeBand v)
  rw [hRead]
  let B:=physicalPoint F E ((A.position a).symm (spaceVector y))
  let T:=actualTimeBand S E (actualBoostTimeAxis τ)
  change ⟪u,(timeAverage b T B) v⟫_ℂ=_
  have hT:Continuous T:=actualTimeBand_cont S E hE _
  rw [timeAverage_apply b hT B]
  have hi:Integrable (fun t:ℝ=>b.normed volume t • T t B):=timeAverage_integrable b (hT.clm_apply continuous_const)
  have hiV:Integrable (fun t:ℝ=>(b.normed volume t • T t B) v):=
    (ContinuousLinearMap.apply ℂ H v).integrable_comp hi
  rw [ContinuousLinearMap.integral_apply hi,←integral_inner hiV,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right]
  unfold T B
  rw [actualCenterPoint_time_transport F hTranslate A a τ ha E t,physicalPoint_element,hEigen,map_add,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change _*(c*G.read _ U V)=c*(_*G.read _ U V)
  ring
#print axioms XuGap.actualCenterBoostPoint_time_matrix
end XuGap
