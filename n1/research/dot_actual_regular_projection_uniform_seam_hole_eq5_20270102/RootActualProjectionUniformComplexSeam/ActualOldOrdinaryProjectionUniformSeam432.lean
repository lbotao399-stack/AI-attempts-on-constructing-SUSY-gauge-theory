import ActualOldOrdinaryProjectionSeamPuncture432
import ActualOldOrdinaryPrincipalDComplexConeNonzero432
import ActualOldOrdinaryHdenUniformStripActual432
/-! Genuine complex seam of the actual regular full projection.
A common small η at fixed J gives both original Hden guards on
±π faces; the principal D is nonzero there by the actual Wilson
complex cone since the real face coordinate has magnitude π.
No extension of the bare principal pole, no separate-alias seam. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryProjectionUniformSeam432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      1<actualOldOrdinarySpinWidthLiteral432 (s::tail)→
      ∀(p:HistMomentum)(axis:Fin 4), (p axis).re= -Real.pi→
        (∀i,|(p i).re|≤Real.pi)→(∀i,|(p i).im|≤η)→
        actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail)
          (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
        actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) p:=by
  obtain ⟨η0,δ,hη0,hδ,hLower⟩:=actualOldOrdinaryHdenUniformStripActual432 J
  let κ:=actualOldOrdinaryWilsonConeκ432
  let η:=min (η0/2) (min (1/4) (κ*Real.pi/4))
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hη:0<η:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hη0':η≤η0/2:=min_le_left _ _
  have hη4:η≤1/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hηκ:η≤κ*Real.pi/4:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro s tail hJ hAd hm hodd hM p axis haxis hx hy
  let steps:=s::tail
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have haxis':(p' axis).re=Real.pi:=by
    simp [p',actualHistoryMomentumTranslate432,Pi.single_apply,haxis,Complex.add_re,Complex.mul_re] <;> ring
  have hx'(i:Fin 4):|(p' i).re|≤Real.pi:=by
    by_cases hi:i=axis
    · subst i;rw [haxis',abs_of_nonneg Real.pi_pos.le]
    · simpa [p',actualHistoryMomentumTranslate432,Pi.single_apply,hi] using hx i
  have hy'(i:Fin 4):|(p' i).im|≤η:=by
    by_cases hi:i=axis
    · subst i;simpa [p',actualHistoryMomentumTranslate432,Pi.single_apply,Complex.add_im,Complex.mul_im] using hy axis
    · simpa [p',actualHistoryMomentumTranslate432,Pi.single_apply,hi] using hy i
  have hD(q:HistMomentum)(hxq:∀i,|(q i).re|≤Real.pi)(hyq:∀i,|(q i).im|≤η)
      (hqaxis:|(q axis).re|=Real.pi):actualOldOrdinarySpinPrincipalDLiteral432 steps q≠0:=by
    let X:=actualOldOrdinaryWilsonL1Real432 (fun i=>(q i).re)
    let Y:=actualOldOrdinaryWilsonL1Real432 (fun i=>(q i).im)
    have hX:Real.pi≤X:=by rw [←hqaxis];exact actualOldOrdinaryWilsonL1Coord432 (fun i:Fin 4=>(q i).re) axis
    have hY:Y≤4*η:=by
      unfold Y actualOldOrdinaryWilsonL1Real432
      calc
        _≤∑i:Fin 4,η:=Finset.sum_le_sum fun i _=>hyq i
        _=4*η:=by simp [nsmul_eq_mul]
    have hY1:Y≤1:=by linarith
    have hYκ:Y≤κ*X:=by
      calc
        _≤4*η:=hY
        _≤κ*Real.pi:=by linarith
        _≤κ*X:=mul_le_mul_of_nonneg_left hX hκ.le
    exact actualOldOrdinaryPrincipalDComplexConeNonzero432 steps q
      (fun i=>(hxq i).trans (by linarith [Real.pi_pos])) (lt_of_lt_of_le Real.pi_pos hX) hY1 hYκ
  have hH(q:HistMomentum)(hxq:∀i,|(q i).re|≤Real.pi)(hyq:∀i,|(q i).im|≤η):
      actualOldOrdinaryVariableSpinHden432 steps q≠0:=by
    have hq:q∈actualHistoryComplexBox432 η0:=by
      intro i
      exact ⟨lt_of_le_of_lt (hxq i) (by linarith),lt_of_le_of_lt (hyq i) (by linarith)⟩
    exact norm_pos_iff.mp (lt_of_lt_of_le hδ (hLower s tail hJ hAd hm hodd q hq))
  exact actualOldOrdinaryProjectionSeamPuncture432 steps hM p axis
    (hD p hx hy (by rw [haxis,abs_neg,abs_of_nonneg Real.pi_pos.le])) (hH p hx hy)
    (hD p' hx' hy' (by rw [haxis',abs_of_nonneg Real.pi_pos.le])) (hH p' hx' hy')
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryProjectionUniformSeam432
