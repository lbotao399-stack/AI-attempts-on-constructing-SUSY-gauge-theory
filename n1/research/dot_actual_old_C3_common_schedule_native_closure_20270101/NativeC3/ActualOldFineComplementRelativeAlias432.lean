import ActualOldFineComplementFactorEntry432
import ActualOldFineComplementHodgeFactor432
import ActualOldFineComplementVecNormBound432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix
theorem actualOldFineComplementRelativeAlias432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (D H:ℝ)(hD:0≤D)(hH:0≤H)
    (hF:∀a b,‖actualOrdinaryFineComplement432 S step p l a b‖≤D*Real.sqrt (actualHistQNormSq432 p))
    (hM:∀a b,‖actualRegularHsymbol (actualOrdinaryPoleStep S step) p a b‖≤H)
    (hT:ActualOrdinaryCorrectedTTransferAt432 S step p)
    (hHi:IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)))
    (hO:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (u:HistTwo→ℂ):
    actualHistVecNormSq432 (actualOrdinaryFineComplement432 S step p l*ᵥu)≤
      64*(144*D*H)^2*actualHistVecNormSq432 (actualOrdinaryCoarseComplement432 S step p*ᵥu):=by
  let F:=actualOrdinaryFineComplement432 S step p l
  let C:=actualOrdinaryCoarseComplement432 S step p
  by_cases hq:histQ p=0
  · have hz:(actualHistQNormSq432 p)=0:=by simp [actualHistQNormSq432,hq]
    have hf:F=0:=by
      ext a b
      have h:=hF a b
      rw [hz,Real.sqrt_zero,mul_zero] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    change actualHistVecNormSq432 (F*ᵥu)≤64*(144*D*H)^2*actualHistVecNormSq432 (C*ᵥu)
    rw [hf,Matrix.zero_mulVec]
    simp [actualHistVecNormSq432]
    positivity
  · let P:Matrix HistThree HistThree ℂ:=
      ((actualHistQNormSq432 p:ℂ)⁻¹) • (F*actualRegularHsymbol (actualOrdinaryPoleStep S step) p*(histDnext 2 p)ᴴ)
    have hP:∀a b,‖P a b‖≤144*D*H:=
      actualOldFineComplementFactorEntry432 S step p l D H hD hH hq hF hM
    have he:F=P*C:=by
      simpa [P,F,C,Matrix.smul_mul] using actualOldFineComplementHodgeFactor432 S step p l hT hHi hO hq
    have hb:=actualOldFineComplementVecNormBound432 P (C*ᵥu) (144*D*H) (by positivity) hP
    have hc:Fintype.card HistThree=4:=by decide
    rw [hc] at hb
    push_cast at hb
    change actualHistVecNormSq432 (F*ᵥu)≤_
    rw [he,←Matrix.mulVec_mulVec]
    exact hb.trans_eq (by ring)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementRelativeAlias432
