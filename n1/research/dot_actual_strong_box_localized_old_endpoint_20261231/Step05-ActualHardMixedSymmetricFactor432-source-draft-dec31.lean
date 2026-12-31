import Step05ActualHardMixedRightLift432
import ActualHistoryC3SymmetricFactor432

/-! Actual mixed hard-fine parity/coarse right factor survives
literal reality and signed averages; no substitute passive action. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHardMixedRealFactor432
    (F:HistMomentum→Matrix HardFineThree HistThree ℂ)
    (C:HistMomentum→Matrix HardFineThree HistTwo ℂ)(p:HistMomentum)
    (h:F p*histDnext 2 p=C p)
    (hR:F (fun i=>-star (p i))*histDnext 2 (fun i=>-star (p i))=
      C (fun i=>-star (p i)))
    (hC:(C (fun i=>-star (p i))).map star=C p):
    histRectOrdinaryRealSym F p*histDnext 2 p=C p:=by
  have hh:=congrArg (fun M:Matrix HardFineThree HistTwo ℂ=>M.map star) hR
  simp only [Matrix.map_mul (starRingEnd ℂ),actualHistDnextReal432,hC] at hh
  unfold histRectOrdinaryRealSym
  rw [Matrix.smul_mul,Matrix.add_mul,h,hh]
  ext i j
  simp [Matrix.smul_apply,Matrix.add_apply]
  ring

theorem actualHardBhSignedFactor432 (p:HistMomentum)
    (hF:∀σ:HistSignedCoord,
      histRectOrdinaryRealSym actualHardBhRaw (histSignedMomentum σ p)*
        histDnext 2 (histSignedMomentum σ p)=actualHardFineMixedCurl (histSignedMomentum σ p))
    (hCov:∀σ:HistSignedCoord,
      (hardFineCohomologicalAction 3 σ p)⁻¹*
        actualHardFineMixedCurl (histSignedMomentum σ p)*
          histCohomologicalAction 2 σ p=actualHardFineMixedCurl p):
    actualHardBh p*histDnext 2 p=actualHardFineMixedCurl p:=by
  unfold actualHardBh
  simp only [Matrix.smul_mul,Matrix.sum_mul]
  have h (σ:HistSignedCoord):
      ((hardFineCohomologicalAction 3 σ p)⁻¹*
        histRectOrdinaryRealSym actualHardBhRaw (histSignedMomentum σ p)*
        histCohomologicalAction 3 σ p)*histDnext 2 p=actualHardFineMixedCurl p:=by
    calc
      _=(hardFineCohomologicalAction 3 σ p)⁻¹*
        histRectOrdinaryRealSym actualHardBhRaw (histSignedMomentum σ p)*
        (histCohomologicalAction 3 σ p*histDnext 2 p):=by noncomm_ring
      _=(hardFineCohomologicalAction 3 σ p)⁻¹*
        (histRectOrdinaryRealSym actualHardBhRaw (histSignedMomentum σ p)*
          histDnext 2 (histSignedMomentum σ p))*histCohomologicalAction 2 σ p:=by
        rw [←actualHistDnextSignedCovariance432 2 σ p];noncomm_ring
      _=_:=by rw [hF σ,hCov σ]
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card HistSignedCoord=384 by decide,nsmul_eq_mul]
  ext i j
  simp [Matrix.smul_apply]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardBhSignedFactor432
