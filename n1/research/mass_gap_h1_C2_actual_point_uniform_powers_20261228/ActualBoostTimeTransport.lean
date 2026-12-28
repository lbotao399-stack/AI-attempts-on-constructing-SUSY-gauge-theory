import XuGap.ActualBoostPointTimeCovariance
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι) (i:ι)
 (a:L) (τ:ℝ) (ha:X.action.momentum a=rapidityMap actualLongitudinalAxis τ)
include ha in
theorem actualBoostPoint_timeAverage_shift (E:ℝ) (hE:0≤E) (b:ContDiffBump (0:ℝ)) (x z:Momentum):
    timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ)) (physicalPoint (X.fields.form i) E (x+z))=
      S.transport x (timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ)) (physicalPoint (X.fields.form i) E z)):=by
  let T:=actualTimeBand S E (actualBoostTimeAxis τ)
  have hc:Continuous T:=actualTimeBand_cont S E hE _
  rw [timeAverage_apply b hc,timeAverage_apply b hc,←(S.transport x).integral_comp_comm
    (timeAverage_integrable b (hc.clm_apply continuous_const))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [←Complex.coe_smul,map_smul]
  congr 1
  unfold T
  rw [actualBoostPoint_time_transport X i a τ ha,actualBoostPoint_time_transport X i a τ ha]
  rw [show (X.action.position a).symm (t • axis 0)+(x+z)=x+((X.action.position a).symm (t • axis 0)+z) by abel,
    actualPhysicalPoint_transport X i E (x+((X.action.position a).symm (t • axis 0)+z)),S.transport_add,
    ←actualPhysicalPoint_transport X i E ((X.action.position a).symm (t • axis 0)+z)]
#print axioms XuGap.actualBoostPoint_timeAverage_shift
end XuGap
