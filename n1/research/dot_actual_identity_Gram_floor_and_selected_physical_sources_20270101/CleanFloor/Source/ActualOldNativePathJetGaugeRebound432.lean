import ActualOldNativeStepJetGauge432
import ActualOldNativePathJetDeltaOneRebound432

namespace XuGap.ActualNativePathJetPrice851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01 ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldJetGaugeProduct432(g h k:SU2)(A B:Mat2):
    (fundamental g*A*fundamental h⁻¹)*(fundamental h*B*fundamental k⁻¹)=
      fundamental g*(A*B)*fundamental k⁻¹:=by
  rw [show (fundamental g*A*fundamental h⁻¹)*(fundamental h*B*fundamental k⁻¹)=
    fundamental g*A*(fundamental h⁻¹*fundamental h)*B*fundamental k⁻¹ by noncomm_ring,
    actualOldFundProductInv432,mul_one]
  noncomm_ring

theorem actualOldPathJetGaugeZero432(g:Site n→SU2)(U:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet (actualOldJetGaugeField432 g U) (actualOldJetGaugeTangent432 g X) x p 0=
      fundamental (g x)*pathJet U X x p 0*fundamental ((g (endSigned x p))⁻¹):=by
  induction p generalizing x with
  | nil=>simp [pathJet,endSigned,actualOldFundInvProduct432]
  | cons s p ih=>
    rw [actualOldPathJetConsZero432,actualOldPathJetConsZero432,
      actualOldStepJetGaugeZero432,ih]
    simp only [endSigned]
    exact actualOldJetGaugeProduct432 _ _ _ _ _

theorem actualOldPathJetGaugeOne432(g:Site n→SU2)(U:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet (actualOldJetGaugeField432 g U) (actualOldJetGaugeTangent432 g X) x p 1=
      fundamental (g x)*pathJet U X x p 1*fundamental ((g (endSigned x p))⁻¹):=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432,actualOldPathJetConsOne432,
      actualOldStepJetGaugeZero432,actualOldStepJetGaugeOne432,
      ih,actualOldPathJetGaugeZero432]
    simp only [endSigned,actualOldJetGaugeProduct432]
    noncomm_ring

end
end XuGap.ActualNativePathJetPrice851
#print axioms XuGap.ActualNativePathJetPrice851.actualOldPathJetGaugeZero432
#print axioms XuGap.ActualNativePathJetPrice851.actualOldPathJetGaugeOne432
