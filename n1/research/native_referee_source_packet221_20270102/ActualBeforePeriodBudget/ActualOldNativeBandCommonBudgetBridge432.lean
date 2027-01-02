import ActualOldNativeBandCommonEnvelopeReindex432
import ActualOldNativeBandErrorCommonEnvelopeCompleteRows432
import ActualOldNativeBandTransportCommonEnvelopeCompleteRows432
import ActualNativePathCommonJetEnvelope432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 500000
variable {n:ℕ}[NeZero n]{Read:Type}
theorem actualOldNativeBandTransportCommonBudget432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(Kprice:ℝ)(hK:0≤Kprice)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualNativePathBudget432 (actualOldNativeBandTransportCommonEnvelope432 F cut Kprice hK rm stride a).bank
      (ENNReal.ofReal (3*Kprice/24)*(∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p))):=by
  have h:=actualOldNativeBandTransportCommonEnvelopeCompleteRows432 F cut Kprice hK rm stride a
  constructor
  · rintro ⟨i,c⟩
    exact (actualOldNativeBandTransportCommonRowReindex432 F cut Kprice hK rm stride a i c).le.trans (h.1 i c)
  · rintro ⟨j,d⟩
    exact (actualOldNativeBandTransportCommonColReindex432 F cut Kprice hK rm stride a j d).le.trans (h.2 j d)
theorem actualOldNativeBandErrorCommonBudget432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (cut:NativeSite n)(η K ηprice Kprice:ℝ)(hη:0<ηprice)(hK:0<Kprice)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ)(ha:0≤a):
    ActualNativePathBudget432 (actualOldNativeBandErrorCommonEnvelope432 F cut η K ηprice Kprice hη hK rm stride a).bank
     (ENNReal.ofReal ηprice*(ENNReal.ofReal (48*(2*Kprice/(24:ℝ)^2))*(∑'p:ActualOldNativeBandPath432,ENNReal.ofReal (actualOldNativeBandAllSpinMoment432 F stride a p))^2)):=by
  have h:=actualOldNativeBandErrorCommonEnvelopeCompleteRows432 F cut η K ηprice Kprice hη hK rm stride a ha
  constructor
  · rintro ⟨i,c⟩
    exact (actualOldNativeBandErrorCommonRowReindex432 F cut η K ηprice Kprice hη hK rm stride a i c).le.trans (h.1 i c)
  · rintro ⟨j,d⟩
    exact (actualOldNativeBandErrorCommonColReindex432 F cut η K ηprice Kprice hη hK rm stride a j d).le.trans (h.2 j d)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandTransportCommonBudget432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorCommonBudget432
