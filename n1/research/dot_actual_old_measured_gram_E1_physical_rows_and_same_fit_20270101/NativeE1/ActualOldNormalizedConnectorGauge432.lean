import ActualOldNativeStepJetGauge432
import ActualOldBasedFrameGauge432

/-! Literal actual protected normalized quaternion matrix mean
from ActualFirstProtectedPredictorReadAgreement432, exact split.
Left/right actual unitary endpoint transport preserves radius.
True nonzero and derivative branch remain physical receipts. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section

def actualFirstProtectedNormalizedMean432 (Q:Mat2):Mat2:=
  ((Real.sqrt ((Matrix.trace (star Q*Q)).re/2):ℝ):ℂ)⁻¹ • Q

theorem actualOldNormalizedConnectorRadiusGauge432(Q:Mat2)(u v:SU2):
    Matrix.trace (star (fundamental u*Q*fundamental v⁻¹)*(fundamental u*Q*fundamental v⁻¹))=
      Matrix.trace (star Q*Q):=by
  rw [star_mul,star_mul,←fund_inv,←fund_inv,inv_inv]
  rw [show fundamental v* (star Q*fundamental u⁻¹)*(fundamental u*Q*fundamental v⁻¹)=
    fundamental v*star Q*(fundamental u⁻¹*fundamental u)*Q*fundamental v⁻¹ by noncomm_ring,
    actualOldFundProductInv432,mul_one]
  rw [Matrix.trace_mul_comm,show fundamental v⁻¹*(fundamental v*star Q*Q)=
     (fundamental v⁻¹*fundamental v)*star Q*Q by noncomm_ring,
     actualOldFundProductInv432,one_mul]

theorem actualOldNormalizedConnectorGauge432(Q:Mat2)(u v:SU2):
    actualFirstProtectedNormalizedMean432 (fundamental u*Q*fundamental v⁻¹)=
      fundamental u*actualFirstProtectedNormalizedMean432 Q*fundamental v⁻¹:=by
  unfold actualFirstProtectedNormalizedMean432
  rw [actualOldNormalizedConnectorRadiusGauge432]
  simp [Matrix.mul_smul,Matrix.smul_mul]

theorem actualOldNormalizedConnectorMeanGauge432 {D:Type}[Fintype D](Q:D→Mat2)(w:D→ℂ)(u v:SU2):
    actualFirstProtectedNormalizedMean432 (∑d,w d • (fundamental u*Q d*fundamental v⁻¹))=
      fundamental u*actualFirstProtectedNormalizedMean432 (∑d,w d • Q d)*fundamental v⁻¹:=by
  rw [←actualOldNormalizedConnectorGauge432]
  congr 1
  simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNormalizedConnectorGauge432
#print axioms Step17Source.Occupied.HardTwo.actualOldNormalizedConnectorMeanGauge432
