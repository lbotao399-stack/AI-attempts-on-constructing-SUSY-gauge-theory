import ActualOrdinaryPhysicalAliasL0Gauge432

/-! Actual completed real fibre lower. The quotient representative
is the genuine high transverse/current Qbox gauge choice, and
the literal L0R=G recovers its difference from the same physical
completed site matrix. All displayed constants before L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualOrdinaryAliasJointNormSq432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):ℝ:=
  actualOrdinaryAliasWeightedFine432 step p a+‖χ‖^2

def actualOrdinaryBareCompletedEnergy432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):ℝ:=
  actualOrdinaryBareAliasFineEnergy432 steps step p a+
    step.κ*actualOrdinaryAliasNoiseEnergy432 step p a χ+
      actualOrdinaryAliasSiteNormSq432 step (actualOrdinaryL0ScalarAliasMode432 step p a χ)

def actualOrdinaryCompletionUpperConst432 (J:ℕ):ℝ:=36+4*actualX0AliasBeforeLConst432 J

def actualOrdinaryRecoverySquareConst432 (J:ℕ):ℝ:=1+actualOrdinaryQuotientBoxMassConst432 J

def actualOrdinaryBareCompletedLowerCost432 (J Jcur:ℕ)(κmin κcur:ℝ):ℝ:=
  (2+4*actualOrdinaryRecoverySquareConst432 Jcur*actualOrdinaryCompletionUpperConst432 Jcur)*
    (actualOrdinaryBareFiberQuotientFineConst432 J Jcur κmin+
      actualOrdinaryFiberQuotientNoiseConst432 Jcur/κcur)+4*actualOrdinaryRecoverySquareConst432 Jcur

private theorem normSubSq432 (a b:ℂ):‖a-b‖^2≤2*‖a‖^2+2*‖b‖^2:=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖a‖-‖b‖)])

theorem actualOrdinaryAliasJointSubBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a b:HistAlias step.L→Fin 4→ℂ)(χ ξ:ℂ)(hr:∀i,(p i).im=0):
    actualOrdinaryAliasJointNormSq432 step p (a-b) (χ-ξ)≤
      2*actualOrdinaryAliasJointNormSq432 step p a χ+
        2*actualOrdinaryAliasJointNormSq432 step p b ξ:=by
  unfold actualOrdinaryAliasJointNormSq432 actualOrdinaryAliasWeightedFine432
  have hs:(∑l:HistAlias step.L,
        ((histDelta (histAliasMomentum step.L p l)).re+(1/(step.L:ℝ))^2)*
          actualOrdinaryAliasPotentialNormSq432 ((a-b) l))≤
      ∑l:HistAlias step.L,
        ((histDelta (histAliasMomentum step.L p l)).re+(1/(step.L:ℝ))^2)*
          (2*actualOrdinaryAliasPotentialNormSq432 (a l)+2*actualOrdinaryAliasPotentialNormSq432 (b l)):=by
    apply Finset.sum_le_sum
    intro l _
    have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
    apply mul_le_mul_of_nonneg_left
    · unfold actualOrdinaryAliasPotentialNormSq432
      simp_rw [Pi.sub_apply,Complex.normSq_eq_norm_sq]
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _=>normSubSq432 (a l i) (b l i))
    · rw [actualHistDeltaRealNormSum432 _ hk]; positivity
  simp_rw [mul_add,Finset.sum_add_distrib,show ∀x y:ℝ,x*(2*y)=2*(x*y) by intros; ring,
    ←Finset.mul_sum] at hs
  have hs':=mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
  nlinarith [hs',normSubSq432 χ ξ]

theorem actualOrdinaryAliasSiteSubBound432 (step:ActualOrdinaryHistoryStep)
    (f g:HistAlias step.L→ℂ):
    actualOrdinaryAliasSiteNormSq432 step (f-g)≤
      2*actualOrdinaryAliasSiteNormSq432 step f+2*actualOrdinaryAliasSiteNormSq432 step g:=by
  unfold actualOrdinaryAliasSiteNormSq432
  have hs:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>normSubSq432 (f i) (g i))
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at hs
  have h:=mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
  simpa [Pi.sub_apply,mul_add,mul_assoc,mul_comm,mul_left_comm] using h

theorem actualOrdinaryBareCompletedRealFiberBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:Momentum)(hp:p∈physicalMomentumBox)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    let pc:HistMomentum:=fun i=>(p i:ℂ)
    actualOrdinaryAliasJointNormSq432 step pc a χ≤
      actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ*
        actualOrdinaryBareCompletedEnergy432 steps step pc a χ:=by
  dsimp only
  let pc:HistMomentum:=fun i=>(p i:ℂ)
  let v:=actualOrdinaryQuotientFine432 step pc a χ
  let ξ:=actualOrdinaryQuotientCoarse432 step pc a χ
  let L:=actualOrdinaryL0ScalarAliasMode432 step pc
  let U:=actualOrdinaryAliasJointNormSq432 step pc
  let S:=actualOrdinaryAliasSiteNormSq432 step
  let f:=L v ξ-L a χ
  let E:=actualOrdinaryRecoverySquareConst432 step.J
  let D:=actualOrdinaryCompletionUpperConst432 step.J
  let F:=actualOrdinaryBareFiberQuotientFineConst432 J step.J κmin
  let N:=actualOrdinaryFiberQuotientNoiseConst432 step.J
  let qF:=actualOrdinaryBareAliasFineEnergy432 steps step pc a
  let qN:=actualOrdinaryAliasNoiseEnergy432 step pc a χ
  have hr:∀i,(pc i).im=0:=by intro i; simp [pc]
  have hx:∀i,|(pc i).re|≤3*Real.pi/2:=by
    intro i; simp [pc]; have hi:=hp i; rw [abs_le]; constructor <;> linarith [Real.pi_pos,hi.1,hi.2]
  have hξ:ξ=0:=actualOrdinaryQuotientCoarseZero432 step pc a χ hr hx
  have hV:U v ξ≤F*qF+N*qN:=by
    unfold U actualOrdinaryAliasJointNormSq432
    rw [hξ]
    simp
    exact actualOrdinaryBarePhysicalQuotientBound432 J steps hA hJ κmin hmin hκ
      step hOdd hJcur p hp a χ
  have hrec:=actualOrdinaryQuotientGaugeRecoveryExact432 step pc a χ hr
  change v-a=actualOrdinaryAliasGaugeRecoveryFine432 step pc f ∧
    ξ-χ=actualOrdinaryAliasGaugeRecoveryCoarse432 step pc f at hrec
  have hG:U (v-a) (ξ-χ)≤E*S f:=by
    rw [hrec.1,hrec.2]
    unfold U actualOrdinaryAliasJointNormSq432 E actualOrdinaryRecoverySquareConst432
    exact (add_le_add (actualOrdinaryGaugeRecoveryFineBound432 step pc f hr)
      (actualOrdinaryGaugeRecoveryCoarseBound432 step hOdd hJcur pc f hr hx)).trans_eq (by unfold S; ring)
  have hL:S (L v ξ)≤D*U v ξ:=actualOrdinaryL0WeightedUpper432 step pc v ξ hr (by omega)
  have hS:S f≤2*S (L v ξ)+2*S (L a χ):=actualOrdinaryAliasSiteSubBound432 step _ _
  have hU:U a χ≤2*U v ξ+2*U (v-a) (ξ-χ):=by
    have h:=actualOrdinaryAliasJointSubBound432 step pc v (v-a) ξ (ξ-χ) hr
    simpa using h
  have hE:0≤E:=by unfold E actualOrdinaryRecoverySquareConst432 actualOrdinaryQuotientBoxMassConst432; positivity
  have hD:0≤D:=by unfold D actualOrdinaryCompletionUpperConst432 actualX0AliasBeforeLConst432; positivity
  have hF:0≤F:=by
    unfold F actualOrdinaryBareFiberQuotientFineConst432 actualOrdinaryPrincipalMomentumPrice432
      actualOrdinaryQuotientFilterMassConst432 actualBareUniformMetricLower432
    have hc:=actualOrdinaryPrincipalFilterConstPositive432 step.J
    have hG:=actualBareUniformGhatUpperPositive432 J κmin hmin
    have hH:=actualBareUniformHScalarUpperPositive432 J κmin hmin
    positivity
  have hN:0≤N:=by unfold N actualOrdinaryFiberQuotientNoiseConst432 actualOrdinaryPrincipalMomentumPrice432; positivity
  have hQn:0≤qN:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hQs:0≤S (L a χ):=by unfold S actualOrdinaryAliasSiteNormSq432; positivity
  have hQf:0≤qF:=by
    unfold qF actualOrdinaryBareAliasFineEnergy432
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro l _
    have hm:=actualOrdinaryBareQuotientAliasMembership432 J steps hA hJ κmin hmin hκ step hOdd p hp l
    have hH:=actualOrdinaryBareQuotientRawMetricRealLower432 J steps hA hJ κmin hmin hκ _ hm.1 hm.2
    have h:=actualOrdinarySixFaceRawGramLower432 (actualOrdinaryBareDiagonalHistory432 steps) _ (a l)
      (actualBareUniformMetricLower432 J κmin) hH
    have hx:0≤actualBareUniformMetricLower432 J κmin:=by positivity
    exact (mul_nonneg hx (Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _))).trans h
  have h0:U a χ≤(2+4*E*D)*U v ξ+4*E*S (L a χ):=by
    nlinarith [hU,hG,mul_le_mul_of_nonneg_left hS hE,mul_le_mul_of_nonneg_left hL hE]
  have h1:U a χ≤(2+4*E*D)*(F*qF+N*qN)+4*E*S (L a χ):=
    h0.trans (add_le_add_right (mul_le_mul_of_nonneg_left hV (by positivity)) _)
  unfold actualOrdinaryBareCompletedLowerCost432 actualOrdinaryBareCompletedEnergy432
  change _≤((2+4*E*D)*(F+N/step.κ)+4*E)*(qF+step.κ*qN+S (L a χ))
  have hK:0≤N/step.κ:=div_nonneg hN hκcur.le
  have hNK:(N/step.κ)*step.κ=N:=div_mul_cancel₀ _ hκcur.ne'
  nlinarith [h1,mul_nonneg hF hQf,mul_nonneg hF hQn,mul_nonneg hK hQf,
    mul_nonneg hK hQs,mul_nonneg hF hQs,mul_nonneg hE hQf,mul_nonneg hE hQn]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareCompletedRealFiberBound432
