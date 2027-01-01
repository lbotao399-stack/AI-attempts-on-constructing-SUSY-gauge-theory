import ActualOrdinaryX0AliasSchurRead432
import ActualOrdinaryPhysicalGaugeRecoveryBound432

/-! Literal complete X weighted cost in the actual physical fibre.
The coarse χ is one replicated frame, not one per alias; the
L^4 site metric and μ² prefactor pay it exactly once. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualX0AliasCoarseOnly432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(χ:ℂ):
    HistAlias step.L→ℂ:=
  actualPhysicalResidueAnalysis432 step.L p (fun _=>-χ)

theorem actualX0AliasCompleteSplit432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    actualPhysicalX0AliasMode432 step p a χ=
      actualPhysicalX0AliasMode432 step p a 0+actualX0AliasCoarseOnly432 step p χ:=by
  funext l
  unfold actualPhysicalX0AliasMode432 actualPhysicalResidueAnalysis432
    actualPhysicalX0ResidueMode432 actualX0AliasCoarseOnly432
  simp [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_neg_distrib]

theorem actualAliasPhysicalRealPhaseNorm432 (L:ℕ)(p:HistMomentum)(hr:∀i,(p i).im=0)
    (l r:HistAlias L):
    ‖actualAliasPhysicalPhase432 L p l r‖=1:=by
  unfold actualAliasPhysicalPhase432 histAliasMomentum
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_natCast_im,hr]

theorem actualX0AliasCoarseOnlyNorm432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(χ:ℂ):
    (∑l:HistAlias step.L,‖actualX0AliasCoarseOnly432 step p χ l‖^2)=‖χ‖^2:=by
  let c:=actualX0AliasCoarseOnly432 step p χ
  have hS:actualPhysicalResidueSynthesis432 step.L p c=(fun _=>-χ):=
    actualPhysicalResidueSynthesisAnalysis432 step.L step.hL p _
  have hnorm (r:HistAlias step.L):‖actualPhysicalResidueSynthesis432 step.L 0 c r‖=‖χ‖:=by
    let D:=Complex.exp (Complex.I*∑i:Fin 4,p i*((r i).val-(((step.L-1)/2:ℕ):ℂ))/(step.L:ℂ))
    have hPhase:∀l:HistAlias step.L,
        actualAliasPhysicalPhase432 step.L p l r=D*actualAliasPhysicalPhase432 step.L 0 l r:=by
      intro l
      unfold actualAliasPhysicalPhase432 D
      rw [←Complex.exp_add]
      congr 1
      simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold histAliasMomentum
      ring
    have hD:‖D‖=1:=by unfold D; rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im,Complex.div_natCast_im,hr]
    have hs:=congrFun hS r
    unfold actualPhysicalResidueSynthesis432 at hs
    simp_rw [hPhase,mul_assoc,←Finset.mul_sum] at hs
    have hn:=congrArg norm hs
    simpa [norm_mul,hD,norm_neg,actualPhysicalResidueSynthesis432] using hn
  have hP:=actualPhysicalResidueParseval432 step.L step.hL c
  simp_rw [hnorm] at hP
  have hL:0<(step.L:ℝ)^4:=by positivity
  have hCard:Fintype.card (HistAlias step.L)=step.L^4:=by simp [HistAlias,Fintype.card_fun]
  simp [Finset.sum_const,hCard,nsmul_eq_mul] at hP
  exact (mul_left_cancel₀ hL.ne' hP).symm

def actualX0AliasBeforeLConst432 (J:ℕ):ℝ:=16*((2*J+6:ℕ):ℝ)^6

theorem actualX0AliasSchurBeforeL432 (step:ActualOrdinaryHistoryStep):
    actualX0AliasSchurSquareConst432 step≤(step.L:ℝ)^2*actualX0AliasBeforeLConst432 step.J:=by
  have hN:ActualStationarySide432 step≤(2*step.J+6)*step.L:=by
    unfold ActualStationarySide432 actualOrdinaryStationaryPatchRadius432
    have h:0<(step.J+3)*step.L:=Nat.mul_pos (by omega) step.hL
    omega
  have hn:((ActualStationarySide432 step:ℕ):ℝ)≤((2*step.J+6:ℕ):ℝ)*(step.L:ℝ):=by exact_mod_cast hN
  have hn':((ActualStationarySide432 step-1:ℕ):ℝ)≤((2*step.J+6:ℕ):ℝ)*(step.L:ℝ):=
    (by exact_mod_cast Nat.sub_le (ActualStationarySide432 step) 1).trans hn
  unfold actualX0AliasSchurSquareConst432 actualX0AliasBeforeLConst432
  calc
    _≤16*(((2*step.J+6:ℕ):ℝ)*(step.L:ℝ))*(((2*step.J+6:ℕ):ℝ)*(step.L:ℝ))*
        ((2*step.J+6:ℕ):ℝ)^4:=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) hn (by positivity) (by positivity))
        (by positivity)
    _=_:=by ring

theorem actualX0AliasFineMuWeighted432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ):
    (1/(step.L:ℝ))^4*actualOrdinaryAliasSiteNormSq432 step
      (actualPhysicalX0AliasMode432 step p a 0)≤
      actualX0AliasBeforeLConst432 step.J*actualOrdinaryAliasWeightedFine432 step p a:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hS:=actualX0AliasRealSchur432 step p hr hJ a
  have hC:=actualX0AliasSchurBeforeL432 step
  have hA:(step.L:ℝ)^2*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2)≤
      actualOrdinaryAliasWeightedFine432 step p a:=by
    unfold actualOrdinaryAliasWeightedFine432
    simp_rw [actualOrdinaryAliasPotentialNormSq432,Complex.normSq_eq_norm_sq]
    have hterm:∀l:HistAlias step.L,
        (1/(step.L:ℝ))^2*(∑i:Fin 4,‖a l i‖^2)≤
        ((histDelta (histAliasMomentum step.L p l)).re+(1/(step.L:ℝ))^2)*
          (∑i:Fin 4,‖a l i‖^2):=by
      intro l
      have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
      have hd:0≤(histDelta (histAliasMomentum step.L p l)).re:=by rw [actualHistDeltaRealNormSum432 _ hk]; positivity
      exact mul_le_mul_of_nonneg_right (by linarith [hd]) (Finset.sum_nonneg (fun i _=>sq_nonneg _))
    have hs:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>hterm l)
    rw [←Finset.mul_sum] at hs
    have h:=mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
    convert h using 1 <;> field_simp [hL.ne'] <;> ring
  unfold actualOrdinaryAliasSiteNormSq432
  calc
    _=∑l:HistAlias step.L,‖actualPhysicalX0AliasMode432 step p a 0 l‖^2:=by field_simp [hL.ne']; ring
    _≤actualX0AliasSchurSquareConst432 step*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=hS
    _≤(step.L:ℝ)^2*actualX0AliasBeforeLConst432 step.J*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2):=
      mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg (fun l _=>Finset.sum_nonneg (fun i _=>sq_nonneg _)))
    _≤_:=by rw [mul_comm (step.L:ℝ)^2,mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by unfold actualX0AliasBeforeLConst432; positivity)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0AliasCoarseOnlyNorm432
#print axioms Step17Source.Occupied.Marked.actualX0AliasFineMuWeighted432
