import XuGap.ActualCenterPointTransport
noncomputable section
open MeasureTheory Filter Topology
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hTranslate:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v) (A:LorentzAction S L)
 (a:L) (τ:ℝ) (ha:A.momentum a=rapidityMap actualLongitudinalAxis τ)
include hTranslate ha in
theorem actualCenterBoostPoint_timeAverage_shift (E:ℝ) (hE:0≤E) (b:ContDiffBump (0:ℝ)) (x z:Momentum):
    timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ)) (physicalPoint F E (x+z))=
      S.transport x (timeAverage b (actualTimeBand S E (actualBoostTimeAxis τ)) (physicalPoint F E z)):=by
  let T:=actualTimeBand S E (actualBoostTimeAxis τ)
  have hc:Continuous T:=actualTimeBand_cont S E hE _
  rw [timeAverage_apply b hc,timeAverage_apply b hc,←(S.transport x).integral_comp_comm
    (timeAverage_integrable b (hc.clm_apply continuous_const))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [←Complex.coe_smul,map_smul]
  congr 1
  unfold T
  rw [actualCenterPoint_time_transport F hTranslate A a τ ha,actualCenterPoint_time_transport F hTranslate A a τ ha]
  rw [show (A.position a).symm (t • axis 0)+(x+z)=x+((A.position a).symm (t • axis 0)+z) by abel,
    actualCenterPoint_transport F hTranslate E (x+((A.position a).symm (t • axis 0)+z)),S.transport_add,
    ←actualCenterPoint_transport F hTranslate E ((A.position a).symm (t • axis 0)+z)]
#print axioms XuGap.actualCenterBoostPoint_timeAverage_shift
end XuGap
