import ActualOldOrdinaryProjectionSeamPuncture432
import ActualOldOrdinaryPrincipalDComplexConeNonzero432
import ActualOldOrdinaryHdenUniformStripActual432
import ActualOldOrdinaryBareBandProjection432
/-! Actual complete regular projection local complex seam on both
overlapping boxes, including literal bare incoming projection. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 1800000
theorem actualOldOrdinaryGramProjectionLocalSeam432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(p:HistMomentum)(axis:Fin 4),p∈actualHistoryComplexBox432 η→
        actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 η→
        actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail)
          (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
             actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p:=by
  obtain ⟨ηH,δ,hηH,hδ,hLower⟩:=actualOldOrdinaryHdenUniformStripActual432 J
  let κ:=actualOldOrdinaryWilsonConeκ432
  let η:=min (ηH/2) (min (Real.pi/4) (min (1/4) (κ*Real.pi/8)))
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hη:0<η:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hηH':η≤ηH/2:=min_le_left _ _
  have hηπ:η≤Real.pi/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hη4:η≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηκ:η≤κ*Real.pi/8:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η,hη,?_⟩
  intro s tail hJ hAd hm hodd p axis hp hp'
  let steps:=s::tail
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hL3:3≤s.L:=by cases tail <;> exact hAd.2.1
  have hM:1<actualOldOrdinarySpinWidthLiteral432 steps:=by
    have ht:=actualOldOrdinarySpinWidthPos432 tail
    change 1<s.L*actualOldOrdinarySpinWidthLiteral432 tail
    nlinarith
  have hguards(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 η)(haxis:Real.pi/2≤|(q axis).re|):
      actualOldOrdinarySpinPrincipalDLiteral432 steps q≠0 ∧ actualOldOrdinaryVariableSpinHden432 steps q≠0:=by
    let X:=actualOldOrdinaryWilsonL1Real432 (fun i=>(q i).re)
    let Y:=actualOldOrdinaryWilsonL1Real432 (fun i=>(q i).im)
    have hX:Real.pi/2≤X:=haxis.trans (actualOldOrdinaryWilsonL1Coord432 (fun i:Fin 4=>(q i).re) axis)
    have hY:Y≤4*η:=by
      unfold Y actualOldOrdinaryWilsonL1Real432
      calc
        _≤∑i:Fin 4,η:=Finset.sum_le_sum fun i _=>(hq i).2.le
        _=4*η:=by simp [nsmul_eq_mul]
    have hYκ:Y≤κ*X:=by
      calc
        _≤4*η:=hY
        _≤κ*(Real.pi/2):=by linarith
        _≤κ*X:=mul_le_mul_of_nonneg_left hX hκ.le
    have hx(i:Fin 4):|(q i).re|≤3*Real.pi/2:=by have h:=(hq i).1;linarith
    have hqH:q∈actualHistoryComplexBox432 ηH:=by
      intro i
      exact ⟨lt_of_lt_of_le (hq i).1 (by linarith), (hq i).2.trans_le (by linarith)⟩
    exact ⟨actualOldOrdinaryPrincipalDComplexConeNonzero432 steps q hx
      (lt_of_lt_of_le (by positivity) hX) (by linarith) hYκ,
      norm_pos_iff.mp (lt_of_lt_of_le hδ (hLower s tail hJ hAd hm hodd q hqH))⟩
  have ha:(p' axis).re=(p axis).re+2*Real.pi:=by
    simp [p',actualHistoryMomentumTranslate432,Pi.single_apply,Complex.add_re,Complex.mul_re]
  have h0:|(p axis).re|≥Real.pi/2:=by
    have h:=abs_lt.mp (hp' axis).1
    change -(Real.pi+η)<(p' axis).re ∧ (p' axis).re<Real.pi+η at h
    rw [ha] at h
    have hn:(p axis).re≤0:=by linarith [h.2,Real.pi_pos]
    rw [abs_of_nonpos hn]
    linarith [h.2]
  have h1:|(p' axis).re|≥Real.pi/2:=by
    have h:=abs_lt.mp (hp axis).1
    have hn:0≤(p' axis).re:=by rw [ha];linarith [h.1,Real.pi_pos]
    rw [abs_of_nonneg hn,ha]
    linarith [h.1]
  obtain ⟨hD,hH⟩:=hguards p hp h0
  obtain ⟨hD',hH'⟩:=hguards p' hp' h1
  exact actualOldOrdinaryProjectionSeamPuncture432 steps hM p axis hD hH hD' hH'

theorem actualOldOrdinaryGramBareProjectionSeam432(p:HistMomentum)(axis:Fin 4):
    actualOldOrdinaryVariableSpinProjectionLiteral432 []
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryVariableSpinProjectionLiteral432 [] p:=by
  let q:=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hsin(i:Fin 4):Complex.sin (q i)=Complex.sin (p i):=by
    by_cases h:i=axis
    · subst i
      unfold q actualHistoryMomentumTranslate432
      simp [Complex.sin_add_two_pi]
    · simp [q,actualHistoryMomentumTranslate432,Pi.single_apply,h]
  have hcos(i:Fin 4):Complex.cos (q i)=Complex.cos (p i):=by
    by_cases h:i=axis
    · subst i
      unfold q actualHistoryMomentumTranslate432
      simp [Complex.cos_add_two_pi]
    · simp [q,actualHistoryMomentumTranslate432,Pi.single_apply,h]
  have hK:actualOldOrdinaryBandKLiteral432 q=actualOldOrdinaryBandKLiteral432 p:=by
    unfold actualOldOrdinaryBandKLiteral432
    simp_rw [hcos]
  have hO:actualOldOrdinaryBandOmegaLiteral432 q=actualOldOrdinaryBandOmegaLiteral432 p:=by
    unfold actualOldOrdinaryBandOmegaLiteral432
    simp_rw [hK,hsin]
  obtain ⟨hD,_,_,_,_⟩:=actualOldOrdinaryBarePrincipal432 q
  obtain ⟨hD',_,_,_,_⟩:=actualOldOrdinaryBarePrincipal432 p
  obtain ⟨hH,hN⟩:=actualOldOrdinaryBareHdenNum432 q
  obtain ⟨hH',hN'⟩:=actualOldOrdinaryBareHdenNum432 p
  change actualOldOrdinaryVariableSpinProjectionLiteral432 [] q=actualOldOrdinaryVariableSpinProjectionLiteral432 [] p
  unfold actualOldOrdinaryVariableSpinProjectionLiteral432
  rw [hD,hD',hH,hH',hN,hN',hK,hO]
  simp_rw [hsin]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGramProjectionLocalSeam432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryGramBareProjectionSeam432
