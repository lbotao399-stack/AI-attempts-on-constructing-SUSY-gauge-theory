import ActualOrdinaryPhysicalX0WeightedBound432

/-! Before-L upper bound for the literal actual L0 alias row.
Only four actual T powers and one μ²T³X occur. The fine gauge
transpose costs its own actual Δ-weighted norm; coarse frame
replication is paid once by μ². -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinarySiteTauNormLeOne432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(hr:∀i,(p i).im=0):
    ‖actualOrdinarySiteAliasTau432 step p l‖≤1:=by
  have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by
    intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
  have hG:=actualOrdinaryGaugeSiteSymbolNormLower432 step (histAliasMomentum step.L p l) hk
  have hp:0<‖actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)‖:=
    (show 0<(1/(step.L:ℝ))^2 by positivity).trans_le hG
  unfold actualOrdinarySiteAliasTau432
  rw [norm_div,norm_pow,norm_div,norm_one,Complex.norm_natCast]
  exact (div_le_iff₀ hp).mpr (by simpa using hG)

theorem actualOrdinaryAliasFineTransposeWeighted432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ)
    (hr:∀i,(p i).im=0):
    actualOrdinaryAliasSiteNormSq432 step
      (fun l=>∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i)≤
      actualOrdinaryAliasWeightedFine432 step p a:=by
  unfold actualOrdinaryAliasSiteNormSq432 actualOrdinaryAliasWeightedFine432
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro l _
  let k:=histAliasMomentum step.L p l
  have hk:∀i,(k i).im=0:=by intro i; simp [k,histAliasMomentum,Complex.div_natCast_im,hr]
  have h0:‖∑i:Fin 4,-histQ (-k) i*a l i‖≤∑i:Fin 4,‖histQ k i‖*‖a l i‖:=by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul,norm_neg,←show histQstar k i=histQ (-k) i from rfl,
      actualHistQStarReal432 k hk,norm_star]
  have hCS:(∑i:Fin 4,‖histQ k i‖*‖a l i‖)^2≤
      (∑i:Fin 4,‖histQ k i‖^2)*(∑i:Fin 4,‖a l i‖^2):=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _=>sq_nonneg _) (fun i _=>sq_nonneg _) (fun i _=>by ring_nf)
  change ‖∑i:Fin 4,-histQ (-k) i*a l i‖^2≤_
  calc
    _≤(∑i:Fin 4,‖histQ k i‖^2)*(∑i:Fin 4,‖a l i‖^2):=
      (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans hCS
    _≤_:=by
      rw [←actualHistDeltaRealNormSum432 k hk]
      unfold actualOrdinaryAliasPotentialNormSq432
      simp_rw [Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
        (Finset.sum_nonneg (fun i _=>sq_nonneg _))

def actualOrdinaryL0ScalarAliasMode432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(l:HistAlias step.L):ℂ:=
  (∑i:Fin 4,actualOrdinarySiteAliasTau432 step p l^i.val)*
    (∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i)+
      (1/(step.L:ℂ))^2*actualOrdinarySiteAliasTau432 step p l^3*
        actualPhysicalX0AliasMode432 step p a χ l

theorem actualOrdinaryL0ScalarAliasModeUpper432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(l:HistAlias step.L)
    (hr:∀i,(p i).im=0):
    ‖actualOrdinaryL0ScalarAliasMode432 step p a χ l‖^2≤
      32*‖∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i‖^2+
        2*(1/(step.L:ℝ))^4*‖actualPhysicalX0AliasMode432 step p a χ l‖^2:=by
  let τ:=actualOrdinarySiteAliasTau432 step p l
  let R:=∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i
  let X:=actualPhysicalX0AliasMode432 step p a χ l
  have ht:‖τ‖≤1:=actualOrdinarySiteTauNormLeOne432 step p l hr
  have hs:‖∑i:Fin 4,τ^i.val‖≤4:=by
    apply (norm_sum_le _ _).trans
    simp_rw [norm_pow]
    calc
      _≤∑i:Fin 4,(1:ℝ):=Finset.sum_le_sum (fun i _=>pow_le_one₀ (norm_nonneg _) ht)
      _=4:=by simp
  have hμ:‖(1/(step.L:ℂ))^2‖=(1/(step.L:ℝ))^2:=by simp [norm_pow,norm_div]
  have h:(‖actualOrdinaryL0ScalarAliasMode432 step p a χ l‖)≤
      4*‖R‖+(1/(step.L:ℝ))^2*‖X‖:=by
    unfold actualOrdinaryL0ScalarAliasMode432
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_mul,norm_pow,hμ]
    exact add_le_add (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      (by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) ht _) (norm_nonneg _)).trans_eq (one_mul _))
  have hs':=pow_le_pow_left₀ (norm_nonneg _) h 2
  change _≤32*‖R‖^2+2*(1/(step.L:ℝ))^4*‖X‖^2
  exact hs'.trans (by nlinarith [sq_nonneg (4*‖R‖-(1/(step.L:ℝ))^2*‖X‖)])

theorem actualOrdinaryL0WeightedUpper432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(hr:∀i,(p i).im=0)(hJ:0<step.J):
    actualOrdinaryAliasSiteNormSq432 step (actualOrdinaryL0ScalarAliasMode432 step p a χ)≤
      (36+4*actualX0AliasBeforeLConst432 step.J)*
        (actualOrdinaryAliasWeightedFine432 step p a+‖χ‖^2):=by
  let Xf:=actualPhysicalX0AliasMode432 step p a 0
  let Xc:=actualX0AliasCoarseOnly432 step p χ
  let X:=actualPhysicalX0AliasMode432 step p a χ
  let C:=actualX0AliasBeforeLConst432 step.J
  let R:=fun l=>∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i
  let M:=actualOrdinaryAliasWeightedFine432 step p a
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hX:∀l,‖X l‖^2≤2*‖Xf l‖^2+2*‖Xc l‖^2:=by
    intro l
    have he:=congrFun (actualX0AliasCompleteSplit432 step p a χ) l
    change X l=Xf l+Xc l at he
    rw [he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖Xf l‖-‖Xc l‖)])
  have hXs:(1/(step.L:ℝ))^4*actualOrdinaryAliasSiteNormSq432 step X≤2*C*M+2*‖χ‖^2:=by
    have hs:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>hX l)
    simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at hs
    have hf:=actualX0AliasFineMuWeighted432 step p hr hJ a
    have hc:=actualX0AliasCoarseOnlyNorm432 step p hr χ
    change (∑l:HistAlias step.L,‖Xc l‖^2)=_ at hc
    rw [hc] at hs
    unfold actualOrdinaryAliasSiteNormSq432 at hf ⊢
    have hm:(1/(step.L:ℝ))^4*(step.L:ℝ)^4=1:=by field_simp [hL.ne']; ring
    rw [←mul_assoc,hm,one_mul] at hf ⊢
    nlinarith [hf,hs]
  have hR:=actualOrdinaryAliasFineTransposeWeighted432 step p a hr
  have hsum:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>actualOrdinaryL0ScalarAliasModeUpper432 step p a χ l hr)
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hFull:actualOrdinaryAliasSiteNormSq432 step (actualOrdinaryL0ScalarAliasMode432 step p a χ)≤
      32*actualOrdinaryAliasSiteNormSq432 step R+
        2*(1/(step.L:ℝ))^4*actualOrdinaryAliasSiteNormSq432 step X:=by
    unfold actualOrdinaryAliasSiteNormSq432
    have h:=mul_le_mul_of_nonneg_left hsum (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
    convert h using 1 <;> ring
  have hM:0≤M:=by
    unfold M actualOrdinaryAliasWeightedFine432
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro l _
    have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
    rw [actualHistDeltaRealNormSum432 _ hk]
    unfold actualOrdinaryAliasPotentialNormSq432; positivity
  have hC:0≤C:=by unfold C actualX0AliasBeforeLConst432; positivity
  change _≤(36+4*C)*(M+‖χ‖^2)
  nlinarith [hFull,hR,hXs,mul_nonneg hC (sq_nonneg ‖χ‖)]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryL0WeightedUpper432
