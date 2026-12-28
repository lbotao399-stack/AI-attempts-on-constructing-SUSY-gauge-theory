import XuGap.ActualBoostDualTime
import XuGap.ActualTimePointCoreMatrix
import XuGap.CompactProduct
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i j:ι) (a:L) (τ:ℝ) (ha:X.action.momentum a=rapidityMap actualLongitudinalAxis τ)
 (c:ℂ)
 (hEigen:∀ x u v,(X.fields.form i).read x u v=c*(X.fields.form j).read (X.action.position a x)
    (X.action.transform a u) (X.action.transform a v))
include ha in
theorem actualBoostPoint_time_transport (E:ℝ) (t:ℝ) (x:Momentum):
    actualTimeBand S E (actualBoostTimeAxis τ) t (physicalPoint (X.fields.form i) E x)=
      physicalPoint (X.fields.form i) E (((X.action.position a).symm (t • axis 0))+x):=by
  rw [actualTimeBand_matches S E _ _ _ (physicalPoint_nested (X.fields.form i) le_rfl x)]
  rw [S.transport_apply,actualBoostDualTime_move X.action τ t a ha,
    ←neg_smul,actualBoostDualTime_move X.action τ (-t) a ha,neg_smul,map_neg,←S.transport_apply]
  rw [actualPhysicalPoint_transport X i E x,←S.transport_add,←actualPhysicalPoint_transport X i E _]
theorem actualTimeBump_coreRead (b:ContDiffBump (0:ℝ)) (u v:S.resolution.smooth) (y:Spatial):
    actualTimePointCoreRead X j (timeDilate (timeBump b) 2) u v y=
      ∫ t:ℝ,(b.normed volume t:ℂ)*(X.fields.form j).read (t • axis 0+spaceVector y) u v:=by
  unfold actualTimePointCoreRead
  have h (t:ℝ):timeDilate (timeBump b) 2 t*(X.fields.form j).read ((2*t) • axis 0+spaceVector y) u v=
      (2:ℝ) • ((timeBump b) (2*t)*(X.fields.form j).read ((2*t) • axis 0+spaceVector y) u v):=by
    rw [timeDilate_apply _ (by norm_num:0<(2:ℝ)),smul_mul_assoc]
  simp_rw [h]
  rw [time_change_scale (fun t=>timeBump b t*(X.fields.form j).read (t • axis 0+spaceVector y) u v) (by norm_num:0<(2:ℝ))]
  rfl
include ha hEigen in
theorem actualBoostPoint_time_matrix (E:ℝ) (hE:0≤E) (b:ContDiffBump (0:ℝ)) (y:Spatial) (u v:H):
    ⟪u,timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ))
      (physicalPoint (X.fields.form i) E ((X.action.position a).symm (spaceVector y))) v⟫_ℂ=
      c*⟪(X.action.transform a ((S.input E).includeBand u):H),
        ((actualPointTimeMap (X.fields.form j) (timeDilate (timeBump b) 2) y).linear S.resolution
          (X.action.transform a ((S.input E).includeBand v)):H)⟫_ℂ:=by
  let U:=X.action.transform a ((S.input E).includeBand u)
  let V:=X.action.transform a ((S.input E).includeBand v)
  have hf:Function.support ⇑(timeDilate (timeBump b) 2)⊆closedBall (0:ℝ) (b.rOut/2):=by
    simpa using timeBump_support b 1
  rw [actualTimePointCore_matrix X j _ y hf,actualTimeBump_coreRead]
  let B:=physicalPoint (X.fields.form i) E ((X.action.position a).symm (spaceVector y))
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
  rw [actualBoostPoint_time_transport X i a τ ha E t,physicalPoint_element,hEigen,map_add,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  change _*(c*(X.fields.form j).read _ U V)=c*(_*(X.fields.form j).read _ U V)
  ring
#print axioms XuGap.actualBoostPoint_time_transport
#print axioms XuGap.actualTimeBump_coreRead
#print axioms XuGap.actualBoostPoint_time_matrix
end XuGap
