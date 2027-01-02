import ActualOldOrdinaryEndAliasPhysicalSeamCore432
import ActualOldOrdinaryProjectionSeamPuncture432
import ActualOldOrdinaryPrincipalDComplexConeNonzero432
import ActualOldOrdinaryHdenUniformStripActual432
/-! Actual physical local seam over the entire overlapping complex
boxes, not merely the real ±π faces. True adjoining box forces
axis |Re p|>π−w on each side, so actual principal D is nonzero.
Regular end alias sum is periodic by the original permutation.
Particle positive-phase representative applies exact reflection. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000

theorem actualOldOrdinaryRegularEndPhysicalUniformSeam432(J:ℕ):
    ∃η:ℝ,0<η ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(r:ActualOldOrdinaryFineCell432 s.L),
      ActualPhysicalScalarLocalSeam432
        (actualOldOrdinaryEndAliasSymbol432 s.L (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j) r) η ∧
      ActualPhysicalScalarLocalSeam432
        (actualOldOrdinaryEndAliasSymbol432 s.L (actualOldOrdinaryParticleReflectedAlias432 s.L
          (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j)) r) η:=by
  obtain ⟨ηH,δ,hηH,hδ,hLower⟩:=actualOldOrdinaryHdenUniformStripActual432 J
  let κ:=actualOldOrdinaryWilsonConeκ432
  let η:=min (ηH/2) (min (Real.pi/4) (min (1/4) (min (κ*Real.pi/8) (actualHistPrincipalLineLowerConst432/4))))
  have hκ:0<κ:=by dsimp [κ,actualOldOrdinaryWilsonConeκ432,actualOldOrdinaryWilsonConeC432];positivity
  have hc:0<actualHistPrincipalLineLowerConst432:=by unfold actualHistPrincipalLineLowerConst432;positivity
  have hη:0<η:=lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num) (lt_min (by positivity) (by positivity))))
  have hηH':η≤ηH/2:=min_le_left _ _
  have hηπ:η≤Real.pi/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hη4:η≤1/4:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηκ:η≤κ*Real.pi/8:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hηc:η≤actualHistPrincipalLineLowerConst432/4:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η,hη,?_⟩
  intro s tail hJ hAd hm hodd j r
  let steps:=s::tail
  have hL3:3≤s.L:=by cases tail <;> exact hAd.2.1
  have hL:1<s.L:=by omega
  have hLodd:=hodd s (List.mem_cons_self ..)
  have hModd:=actualOldOrdinarySpinWidthOddFromSteps432 tail (fun a ha=>hodd a (List.mem_cons_of_mem s ha))
  have hM:1<actualOldOrdinarySpinWidthLiteral432 steps:=by
    have ht:=actualOldOrdinarySpinWidthPos432 tail
    change 1<s.L*actualOldOrdinarySpinWidthLiteral432 tail
    nlinarith
  have hguards(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 η)(axis:Fin 4)
      (haxis:Real.pi/2≤|(q axis).re|):
      actualOldOrdinarySpinPrincipalDLiteral432 steps q≠0 ∧
      actualOldOrdinaryVariableSpinHden432 steps q≠0 ∧
      actualOldOrdinaryVariableAliasT432 s.L (s.J-1) q (histPrincipalAlias s.L s.hL)≠0:=by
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
    have hy(i:Fin 4):|(q i).im|≤η:=(hq i).2.le
    have hqH:q∈actualHistoryComplexBox432 ηH:=by
      intro i
      exact ⟨lt_of_lt_of_le (hq i).1 (by linarith), (hq i).2.trans_le (by linarith)⟩
    refine ⟨actualOldOrdinaryPrincipalDComplexConeNonzero432 steps q hx
      (lt_of_lt_of_le (by positivity) hX) (by linarith) hYκ,
      norm_pos_iff.mp (lt_of_lt_of_le hδ (hLower s tail hJ hAd hm hodd q hqH)),?_⟩
    exact (actualOldOrdinaryVariableAliasTPrincipalSquareInv432 s.L (s.J-1) s.hL q η hη.le
      (by linarith) (by linarith) hx hy).1
  have hcore(p:HistMomentum)(axis:Fin 4)(hp:p∈actualHistoryComplexBox432 η)
      (hp':actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 η):
      actualOldOrdinaryEndAliasSymbol432 s.L (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j) r
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryEndAliasSymbol432 s.L (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j) r p ∧
      actualOldOrdinaryParticleInverseSymbol432 s.L (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j) r
        (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOldOrdinaryParticleInverseSymbol432 s.L (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j) r p:=by
    let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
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
    obtain ⟨hD,hH,ht⟩:=hguards p hp axis h0
    obtain ⟨hD',hH',ht'⟩:=hguards p' hp' axis h1
    have hP:=actualOldOrdinaryProjectionSeamPuncture432 steps hM p axis hD hH hD' hH'
    have hAlias(l:HistAlias s.L):=
      actualOldOrdinaryRegularEndAliasSeam432 s tail hAd hL hLodd hModd p axis hD hH ht
        p' rfl hD' hH' ht' hP j l r.2
    exact ⟨(actualOldOrdinaryEndAliasPhysicalSeamCore432 s.L hL
      (actualOldOrdinaryHistoryRegularHoleAlias432 s tail j) r p axis (fun l=>(hAlias l).1)).1,
      (actualOldOrdinaryEndAliasPhysicalSeamCore432 s.L hL
      (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j) r p axis (fun l=>(hAlias l).2)).2⟩
  constructor
  · intro p axis hp hp';exact (hcore p axis hp hp').1
  · intro p axis hp hp'
    let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
    have hneg(q:HistMomentum)(hq:q∈actualHistoryComplexBox432 η):(-q)∈actualHistoryComplexBox432 η:=by
      intro i
      simpa only [Pi.neg_apply,Complex.neg_re,Complex.neg_im,abs_neg] using hq i
    have hq:actualHistoryMomentumTranslate432 (-p') (Pi.single axis 1)=-p:=by
      funext i
      simp [p',actualHistoryMomentumTranslate432,Pi.neg_apply]
    have hr:=hcore (-p') axis (hneg p' hp') (by rw [hq];exact hneg p hp)
    have he:=hr.2
    rw [hq] at he
    rw [actualOldOrdinaryParticleInverseReflectedSymbol432 s.L s.hL hLodd _ r (-p),
      actualOldOrdinaryParticleInverseReflectedSymbol432 s.L s.hL hLodd _ r (-p')] at he
    simpa only [neg_neg] using he.symm
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryRegularEndPhysicalUniformSeam432
