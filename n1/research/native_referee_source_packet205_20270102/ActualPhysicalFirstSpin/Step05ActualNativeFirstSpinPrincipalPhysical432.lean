import Step05ActualNativeFirstSpinPrincipalEnds432
import ActualOldOrdinaryGramAliasZeroInverseUniform432

/-! Original first physical cell particle and hole constant reads, with
the actual centered finite DFT (one L^-2) and same original Gram
invertibility on the admitted real origin. Applies to the lifted local
coefficient, never to a finite AP constant eigenmode. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualFirstSpinPrincipalPhase432(s:ActualOrdinaryHistoryStep)(r:HistAlias s.L) :
    actualAliasPhysicalPhase432 s.L 0 (histPrincipalAlias s.L s.hL) r=1 := by
  have h0 : histScale s.L 0 = (0:HistMomentum) := by funext i; simp [histScale]
  unfold actualAliasPhysicalPhase432
  rw [histAliasPrincipalMomentum,h0]
  simp

theorem actualFirstSpinIDFTPrincipal432(s:ActualOrdinaryHistoryStep)(i:Fin 4)
    (q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinarySpinCellIDFT432 s.L 0 (actualFirstSpinSlot432 s i) q =
      if q.2=i then 1/(s.L:ℂ)^2 else 0 := by
  simp [actualFirstSpinSlot432,actualOldOrdinarySpinCellIDFT432,actualOldOrdinaryCellIDFT432,
    actualFirstSpinPrincipalPhase432,eq_comm]

theorem actualFirstSpinDFTPrincipal432(s:ActualOrdinaryHistoryStep)(i:Fin 4)
    (q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinarySpinCellDFT432 s.L 0 q (actualFirstSpinSlot432 s i) =
      if q.2=i then 1/(s.L:ℂ)^2 else 0 := by
  simp [actualFirstSpinSlot432,actualOldOrdinarySpinCellDFT432,actualOldOrdinaryCellDFT432,
    actualFirstSpinPrincipalPhase432]

def actualFirstSpinPhysicalConstant432(s:ActualOrdinaryHistoryStep) : ℂ :=
  ((Real.sqrt (s.L:ℝ):ℝ):ℂ)/(s.L:ℂ)^2

theorem actualFirstSpinPhysicalAmp432(s:ActualOrdinaryHistoryStep) :
    (actualFirstSpinAmp432 s)⁻¹ * (1/(s.L:ℂ)^2)=actualFirstSpinPhysicalConstant432 s:=by
  unfold actualFirstSpinAmp432 actualFirstSpinPhysicalConstant432
  simp [div_eq_mul_inv]

theorem actualFirstSpinGramAdmittedUnit432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hm:1≤s.J-1)(hodd:∀x∈s::tail,x.L%2=1) :
    IsUnit (actualOldOrdinaryHistoryGramAlias432 s tail 0).det := by
  obtain ⟨η,M,K,hη,hM,hK,h⟩:=actualOldOrdinaryGramAliasZeroInverseUniform432 s.J
  have hL:0<(s.L:ℝ):=by exact_mod_cast s.hL
  have hW:0<η/(s.L:ℝ)^2:=by positivity
  have h0:(0:HistMomentum)∈actualHistoryComplexBox432 (η/(s.L:ℝ)^2):=by
    intro i
    simp only [Pi.zero_apply,Complex.zero_re,Complex.zero_im,abs_zero]
    exact ⟨by linarith [Real.pi_pos],hW⟩
  exact (Matrix.isUnit_iff_isUnit_det _).mp (h s tail rfl hAd hm hodd 0 h0).1

theorem actualFirstSpinPhysicalParticleOrigin432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))(hodd:∀x∈s::tail,x.L%2=1)
    (i:Fin 4)(q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinaryHistoryCellEpLiteral432 s tail 0 i q =
      if (i.val < 2) ∧ q.2=i then actualFirstSpinPhysicalConstant432 s else 0 := by
  classical
  let U:=actualOldOrdinarySpinCellDFT432 s.L 0
  let Ui:=actualOldOrdinarySpinCellIDFT432 s.L 0
  let A:=actualOldOrdinaryHistoryCellEpLiteral432 s tail 0
  let B:=actualOldOrdinaryHistoryEpAlias432 s tail 0
  have hU:=actualFirstSpinGramAdmittedUnit432 s tail hAd hm hodd
  have h:= (actualOldOrdinaryHistoryEndsAlias432 s tail (hodd s (by simp)) 0 hU).1
  have he:A=B*Ui:=by
    change A*U=B at h
    calc
      A=A*(U*Ui):=by rw [(actualOldOrdinarySpinCellDFTInverse432 s.L s.hL 0).2,Matrix.mul_one]
      _=(A*U)*Ui:=by simp [Matrix.mul_assoc]
      _=B*Ui:=by rw [h]
  change A i q=_
  rw [he]
  by_cases hi:i.val<2
  · have hB(z):B i z=if z=actualFirstSpinSlot432 s i then (actualFirstSpinAmp432 s)⁻¹ else 0:=by
      simp [B,actualFirstSpinParticleAliasOrigin432 s tail hm hU,hi]
    have hUi : Ui (actualFirstSpinSlot432 s i) q=if q.2=i then 1/(s.L:ℂ)^2 else 0 := actualFirstSpinIDFTPrincipal432 s i q
    rw [actualFirstSpinRowMulOne432 _ _ i (actualFirstSpinSlot432 s i) q _ hB,hUi]
    by_cases e:q.2=i
    · rw [if_pos e,actualFirstSpinPhysicalAmp432]
      simp [hi,e]
    · simp [e,hi]
  · have hB(z):B i z=0:=by simp [B,actualFirstSpinParticleAliasOrigin432 s tail hm hU,hi]
    simp [Matrix.mul_apply,hB,hi]

theorem actualFirstSpinPhysicalHoleOrigin432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))(hodd:∀x∈s::tail,x.L%2=1)
    (q:ActualOldOrdinaryFineSpin432 s.L)(i:Fin 4) :
    actualOldOrdinaryHistoryCellEhLiteral432 s tail 0 q i =
      if (2 ≤ i.val) ∧ q.2=i then actualFirstSpinPhysicalConstant432 s else 0 := by
  classical
  let U:=actualOldOrdinarySpinCellDFT432 s.L 0
  let A:=actualOldOrdinaryHistoryCellEhLiteral432 s tail 0
  let B:=actualOldOrdinaryHistoryEhAlias432 s tail 0
  have hU:=actualFirstSpinGramAdmittedUnit432 s tail hAd hm hodd
  have h:A=U*B:=(actualOldOrdinaryHistoryEndsAlias432 s tail (hodd s (by simp)) 0 hU).2
  change A q i=_
  rw [h]
  by_cases hi : (2 : ℕ) ≤ i.val
  · have hB(z):B z i=if z=actualFirstSpinSlot432 s i then (actualFirstSpinAmp432 s)⁻¹ else 0:=by
      simp [B,actualFirstSpinHoleAliasOrigin432 s tail hm hU,hi]
    have hUq : U q (actualFirstSpinSlot432 s i)=if q.2=i then 1/(s.L:ℂ)^2 else 0 := actualFirstSpinDFTPrincipal432 s i q
    rw [actualFirstSpinColMulOne432 _ _ q (actualFirstSpinSlot432 s i) i _ hB,hUq]
    by_cases e:q.2=i
    · rw [if_pos e,mul_comm,actualFirstSpinPhysicalAmp432]
      simp [e,hi]
    · simp [e,hi]
  · have hB(z):B z i=0:=by simp [B,actualFirstSpinHoleAliasOrigin432 s tail hm hU,hi]
    simp [Matrix.mul_apply,hB,hi]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSpinPhysicalParticleOrigin432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinPhysicalHoleOrigin432
