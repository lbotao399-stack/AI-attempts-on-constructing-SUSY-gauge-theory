import ActualOrdinaryQuotientPrincipalNoise432

/-! Principal weighted cell energy on the exact quotient, paid
by the one actual soft noise and already controlled high row
through the true current filter. No constant grows with L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOrdinaryPrincipalMomentumPrice432:ℝ:=9*Real.pi^2+1

theorem actualOrdinaryPrincipalDeltaPlusMuBound432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    let k:=histAliasMomentum step.L p (histPrincipalAlias step.L step.hL)
    (histDelta k).re+(1/(step.L:ℝ))^2≤
      actualOrdinaryPrincipalMomentumPrice432/(step.L:ℝ)^2:=by
  dsimp only
  rw [actualOrdinaryPrincipalAliasMomentum432]
  let k:=histScale step.L p
  have hk:∀i,(k i).im=0:=by intro i; simp [k,histScale,Complex.div_natCast_im,hr]
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hQ:∀i,‖histQ k i‖≤(3*Real.pi/2)/(step.L:ℝ):=by
    intro i
    have he:k i=((p i).re/(step.L:ℝ):ℂ):=by
      apply Complex.ext <;> simp [k,histScale,Complex.div_natCast_im,Complex.div_natCast_re,hr i]
    unfold histQ
    rw [he]
    have h:=Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(p i).re/(step.L:ℝ))
    exact (by simpa [abs_div,abs_of_pos hL,Real.norm_eq_abs] using h).trans
      (div_le_div_of_nonneg_right (hx i) hL.le)
  rw [actualHistDeltaRealNormSum432 k hk]
  calc
    _≤(∑i:Fin 4,((3*Real.pi/2)/(step.L:ℝ))^2)+(1/(step.L:ℝ))^2:=
      add_le_add_right (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hQ i) 2)) _
    _=_:=by
      unfold actualOrdinaryPrincipalMomentumPrice432
      simp [Fin.sum_univ_succ]
      field_simp [hL.ne'] <;> ring

theorem actualOrdinaryQuotientPrincipalWeightedEnergy432
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJ:1≤step.J)
    (p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (hr:∀j,(p j).im=0)(hx:∀j,|(p j).re|≤3*Real.pi/2):
    let v:=actualOrdinaryQuotientFine432 step p a χ
    let l0:=histPrincipalAlias step.L step.hL
    let k:=histAliasMomentum step.L p l0
    (actualOrdinaryPrincipalFilterConst432 step.J)^2*
      ((step.L:ℝ)^4*((histDelta k).re+(1/(step.L:ℝ))^2)*
        actualOrdinaryAliasPotentialNormSq432 (v l0))≤
      2*actualOrdinaryPrincipalMomentumPrice432*
        ((∑i:Fin 4,‖actualOrdinaryAliasNoiseMode432 step p a χ i‖^2)+
          (step.L:ℝ)^4*actualOrdinaryQuotientFilterMassConst432 step.J*
            (∑l∈Finset.univ.erase l0,(histDelta (histAliasMomentum step.L p l)).re*
              actualOrdinaryAliasPotentialNormSq432 (v l))):=by
  dsimp only
  let v:=actualOrdinaryQuotientFine432 step p a χ
  let l0:=histPrincipalAlias step.L step.hL
  let k:=histAliasMomentum step.L p l0
  let c:=actualOrdinaryPrincipalFilterConst432 step.J
  let K:=actualOrdinaryPrincipalMomentumPrice432
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hK:0≤K:=by unfold K actualOrdinaryPrincipalMomentumPrice432; positivity
  have hn:0≤actualOrdinaryAliasPotentialNormSq432 (v l0):=
    Finset.sum_nonneg (fun i _=>Complex.normSq_nonneg _)
  have hK0:=actualOrdinaryPrincipalDeltaPlusMuBound432 step p hr hx
  have hPrice:∀i:Fin 4,
      (step.L:ℝ)^2*c^2*‖v l0 i‖^2≤
      2*‖actualOrdinaryAliasNoiseMode432 step p a χ i‖^2+
      2*((step.L:ℝ)^4*actualOrdinaryQuotientFilterMassConst432 step.J*
        (∑l∈Finset.univ.erase l0,(histDelta (histAliasMomentum step.L p l)).re*‖v l i‖^2)):=
    fun i=>actualOrdinaryQuotientPrincipalNoisePrice432 step hOdd hJ p a χ i hr hx
  have hSum:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>hPrice i)
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at hSum
  have hHigh:(∑i:Fin 4,∑l∈Finset.univ.erase l0,(histDelta (histAliasMomentum step.L p l)).re*
        ‖v l i‖^2)=∑l∈Finset.univ.erase l0,(histDelta (histAliasMomentum step.L p l)).re*
        actualOrdinaryAliasPotentialNormSq432 (v l):=by
    rw [Finset.sum_comm]
    simp [actualOrdinaryAliasPotentialNormSq432,Complex.normSq_eq_norm_sq,Finset.mul_sum]
  rw [hHigh] at hSum
  calc
    _≤c^2*((step.L:ℝ)^4*(K/(step.L:ℝ)^2)*actualOrdinaryAliasPotentialNormSq432 (v l0)):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK0 (by positivity)) hn) (sq_nonneg _)
    _=K*((step.L:ℝ)^2*c^2*∑i:Fin 4,‖v l0 i‖^2):=by
      unfold actualOrdinaryAliasPotentialNormSq432
      simp_rw [Complex.normSq_eq_norm_sq]
      field_simp [hL.ne'] <;> ring
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_left hSum hK
      convert h using 1 <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientPrincipalWeightedEnergy432
