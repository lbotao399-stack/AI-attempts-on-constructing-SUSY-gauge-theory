import ActualOrdinaryQuotientCurvatureInvariant432

/-! Literal actual ordinary-only quotient coercivity on one
physical real coarse fibre. Uses true bare regular H, actual
complete aliases, actual one soft noise and current L weights.
The representative shifts the actual gauge direction; it never
inverts the harmonic principal fine gradient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

def actualOrdinaryAliasWeightedFine432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ):ℝ:=
  (step.L:ℝ)^4*∑l:HistAlias step.L,
    ((histDelta (histAliasMomentum step.L p l)).re+(1/(step.L:ℝ))^2)*
      actualOrdinaryAliasPotentialNormSq432 (a l)

def actualOrdinaryBareAliasFineEnergy432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ):ℝ:=
  (step.L:ℝ)^4*∑l:HistAlias step.L,
    (actualHistorySixFaceGram432 (actualOrdinaryBareDiagonalHistory432 steps)
      (histAliasMomentum step.L p l) (a l) (a l)).re

def actualOrdinaryAliasNoiseEnergy432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):ℝ:=
  ∑i:Fin 4,‖actualOrdinaryAliasNoiseMode432 step p a χ i‖^2

def actualOrdinaryBareFiberQuotientFineConst432 (J Jcur:ℕ)(κmin:ℝ):ℝ:=
  (1+2*actualOrdinaryPrincipalMomentumPrice432*actualOrdinaryQuotientFilterMassConst432 Jcur/
      (actualOrdinaryPrincipalFilterConst432 Jcur)^2)*
    (289/actualBareUniformMetricLower432 J κmin)

def actualOrdinaryFiberQuotientNoiseConst432 (Jcur:ℕ):ℝ:=
  2*actualOrdinaryPrincipalMomentumPrice432/(actualOrdinaryPrincipalFilterConst432 Jcur)^2

theorem actualOrdinaryBareQuotientAliasMembership432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:Momentum)
    (hp:p∈physicalMomentumBox)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L (fun i=>(p i:ℂ)) l
    ActualHistoryRealCube432 k ∧ k∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin):=by
  dsimp only
  let k:=histAliasMomentum step.L (fun i=>(p i:ℂ)) l
  have he:∀i,k i=(physicalAliasMomentum step.L p l i:ℂ):=by
    intro i
    simp [k,histAliasMomentum,physicalAliasMomentum,Int.cast_sub]
  have hb:=actualA0FineAliasMomentumInBox432 step hOdd p hp l
  obtain ⟨hw,hw',_,_⟩:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  constructor
  · intro i
    rw [he]
    exact ⟨by simp,by simp; have h:=hb i; rw [abs_lt]; constructor <;> linarith [Real.pi_pos,h.1,h.2]⟩
  · intro i
    rw [he]
    simp
    have h:=hb i
    constructor
    · rw [abs_lt]; constructor <;> linarith [h.1,h.2]
    · linarith

theorem actualOrdinaryBarePhysicalQuotientBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)
    (p:Momentum)(hp:p∈physicalMomentumBox)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    let pc:HistMomentum:=fun i=>(p i:ℂ)
    let v:=actualOrdinaryQuotientFine432 step pc a χ
    actualOrdinaryAliasWeightedFine432 step pc v≤
      actualOrdinaryBareFiberQuotientFineConst432 J step.J κmin*
        actualOrdinaryBareAliasFineEnergy432 steps step pc a+
      actualOrdinaryFiberQuotientNoiseConst432 step.J*
        actualOrdinaryAliasNoiseEnergy432 step pc a χ:=by
  dsimp only
  let pc:HistMomentum:=fun i=>(p i:ℂ)
  let v:=actualOrdinaryQuotientFine432 step pc a χ
  let k:=histAliasMomentum step.L pc
  let l0:=histPrincipalAlias step.L step.hL
  let B:=Finset.univ.erase l0
  let h:=actualBareUniformMetricLower432 J κmin
  let c:=actualOrdinaryPrincipalFilterConst432 step.J
  let W:=actualOrdinaryQuotientFilterMassConst432 step.J
  let K:=actualOrdinaryPrincipalMomentumPrice432
  let m:=fun l=>((histDelta (k l)).re+(1/(step.L:ℝ))^2)*actualOrdinaryAliasPotentialNormSq432 (v l)
  let G:=fun l=>(actualHistorySixFaceGram432 (actualOrdinaryBareDiagonalHistory432 steps) (k l) (a l) (a l)).re
  let Mf:ℝ:=(step.L:ℝ)^4*∑l∈B,m l
  let M0:ℝ:=(step.L:ℝ)^4*m l0
  let Qf:=actualOrdinaryBareAliasFineEnergy432 steps step pc a
  let Qn:=actualOrdinaryAliasNoiseEnergy432 step pc a χ
  have hr:∀i,(pc i).im=0:=by intro i; simp [pc]
  have hx:∀i,|(pc i).re|≤3*Real.pi/2:=by
    intro i
    simp [pc]
    have hi:=hp i
    rw [abs_le]
    constructor <;> linarith [Real.pi_pos,hi.1,hi.2]
  have hm:∀l,ActualHistoryRealCube432 (k l)∧
      k l∈actualHistoryComplexBox432 (actualBareUniformHWidth432 J κmin):=
    actualOrdinaryBareQuotientAliasMembership432 J steps hA hJ κmin hmin hκ step hOdd p hp
  have hh:0<h:=by
    unfold h actualBareUniformMetricLower432
    exact one_div_pos.mpr (mul_pos (actualBareUniformHScalarUpperPositive432 J κmin hmin)
      (sq_pos_of_pos (actualBareUniformGhatUpperPositive432 J κmin hmin)))
  have hc:0<c:=actualOrdinaryPrincipalFilterConstPositive432 step.J
  have hK:0≤K:=by unfold K actualOrdinaryPrincipalMomentumPrice432; positivity
  have hW:0≤W:=by unfold W actualOrdinaryQuotientFilterMassConst432; positivity
  have hG:∀l,0≤G l:=by
    intro l
    have hH:∀f:HistTwo,h≤(actualRegularHentry (actualOrdinaryBareDiagonalHistory432 steps) (k l) f).re:=
      actualOrdinaryBareQuotientRawMetricRealLower432 J steps hA hJ κmin hmin hκ
        (k l) (hm l).1 (hm l).2
    have hE:=actualOrdinarySixFaceRawGramLower432 (actualOrdinaryBareDiagonalHistory432 steps)
      (k l) (a l) h hH
    exact le_trans (mul_nonneg hh.le (Finset.sum_nonneg (fun f _=>Complex.normSq_nonneg _))) hE
  have hHigh (l:HistAlias step.L)(hl:l∈B):h*m l≤289*G l:=by
    have hE:=actualOrdinaryBareQuotientHighModeEnergy432 J steps hA hJ κmin hmin hκ
      step hOdd pc a χ hr hx l (Finset.mem_erase.mp hl).1 (hm l).1 (hm l).2
    rw [actualOrdinaryQuotientRawGramInvariant432] at hE
    exact hE
  have hMf:h*Mf≤289*Qf:=by
    have hs:=Finset.sum_le_sum (fun l hl=>hHigh l hl)
    simp_rw [←Finset.mul_sum] at hs
    have ht:(∑l∈B,G l)≤∑l:HistAlias step.L,G l:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _=>hG l)
    unfold Mf Qf actualOrdinaryBareAliasFineEnergy432
    nlinarith [mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4),
      mul_le_mul_of_nonneg_left ht (by positivity:(0:ℝ)≤289*(step.L:ℝ)^4)]
  have hMf':Mf≤(289/h)*Qf:=by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hh).mpr (by simpa [mul_comm] using hMf)
  have hPrincipal:=actualOrdinaryQuotientPrincipalWeightedEnergy432 step hOdd hJcur pc a χ hr hx
  have hM0:c^2*M0≤2*K*(Qn+W*Mf):=by
    have hLe:(∑l∈B,(histDelta (k l)).re*actualOrdinaryAliasPotentialNormSq432 (v l))≤
        ∑l∈B,m l:=by
      apply Finset.sum_le_sum
      intro l _
      unfold m
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg (1/(step.L:ℝ))))
        (Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _))
    unfold M0 Qn actualOrdinaryAliasNoiseEnergy432 Mf
    apply hPrincipal.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left hLe (by positivity)) _) (by positivity)
  have hM0':M0≤(2*K/c^2)*(Qn+W*Mf):=by
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    convert hM0 using 1 <;> field_simp [hc.ne'] <;> ring
  have hsum:actualOrdinaryAliasWeightedFine432 step pc v=M0+Mf:=by
    unfold actualOrdinaryAliasWeightedFine432 M0 Mf
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ l0)]
    ring
  rw [hsum]
  unfold actualOrdinaryBareFiberQuotientFineConst432 actualOrdinaryFiberQuotientNoiseConst432
  change M0+Mf≤(1+2*K*W/c^2)*(289/h)*Qf+(2*K/c^2)*Qn
  nlinarith [mul_le_mul_of_nonneg_left hMf' (by positivity:0≤1+2*K*W/c^2),hM0']

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBarePhysicalQuotientBound432
