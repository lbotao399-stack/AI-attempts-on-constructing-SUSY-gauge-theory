import ActualOrdinaryBareQuotientFiberBound432

/-! Exact actual real site G inverse and physical gauge
recovery norm on each literal alias fibre. Fine components
use Δ/g≤1, coarse Qbox uses the true sample p-series and
the exact cancellation L^-4 μ^-4=1. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOrdinaryAliasSiteNormSq432 (step:ActualOrdinaryHistoryStep)
    (f:HistAlias step.L→ℂ):ℝ:=(step.L:ℝ)^4*∑l:HistAlias step.L,‖f l‖^2

def actualOrdinaryAliasGaugeRecoveryPotential432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (f:HistAlias step.L→ℂ)(l:HistAlias step.L):ℂ:=
  f l/actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)

def actualOrdinaryAliasGaugeRecoveryFine432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (f:HistAlias step.L→ℂ)(l:HistAlias step.L)(i:Fin 4):ℂ:=
  -histQ (histAliasMomentum step.L p l) i*actualOrdinaryAliasGaugeRecoveryPotential432 step p f l

def actualOrdinaryAliasGaugeRecoveryCoarse432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (f:HistAlias step.L→ℂ):ℂ:=
  -(∑l:HistAlias step.L,actualOrdinaryQuotientBox432 step p l*
    actualOrdinaryAliasGaugeRecoveryPotential432 step p f l)

theorem actualOrdinaryGaugeSiteSymbolReal432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum)
    (hr:∀i,(k i).im=0):
    actualOrdinaryGaugeSiteSymbol432 step k=
      ((1/(step.L:ℝ))^2+(histDelta k).re:ℝ):=by
  rw [actualOrdinaryGaugeSiteSymbolDelta432,actualOrdinaryAliasDeltaReal432 k hr]
  push_cast
  simp

theorem actualOrdinaryGaugeSiteSymbolNormLower432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum)
    (hr:∀i,(k i).im=0):
    (1/(step.L:ℝ))^2≤‖actualOrdinaryGaugeSiteSymbol432 step k‖:=by
  rw [actualOrdinaryGaugeSiteSymbolReal432 step k hr,Complex.norm_of_nonneg]
  · rw [actualHistDeltaRealNormSum432 k hr]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>sq_nonneg _))
  · rw [actualHistDeltaRealNormSum432 k hr]
    positivity

theorem actualOrdinaryGaugeRecoveryFineBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (f:HistAlias step.L→ℂ)(hr:∀i,(p i).im=0):
    actualOrdinaryAliasWeightedFine432 step p (actualOrdinaryAliasGaugeRecoveryFine432 step p f)≤
      actualOrdinaryAliasSiteNormSq432 step f:=by
  unfold actualOrdinaryAliasWeightedFine432 actualOrdinaryAliasSiteNormSq432
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro l _
  let k:=histAliasMomentum step.L p l
  let g:ℝ:=(histDelta k).re+(1/(step.L:ℝ))^2
  have hk:∀i,(k i).im=0:=by intro i; simp [k,histAliasMomentum,Complex.div_natCast_im,hr]
  have hd:0≤(histDelta k).re:=by rw [actualHistDeltaRealNormSum432 k hk]; positivity
  have hg:0<g:=by dsimp [g]; positivity
  have hμ:(histDelta k).re≤g:=le_add_of_nonneg_right (sq_nonneg _)
  have hG:actualOrdinaryGaugeSiteSymbol432 step k=(g:ℂ):=by
    rw [actualOrdinaryGaugeSiteSymbolReal432 step k hk]
    unfold g; ring
  change g*actualOrdinaryAliasPotentialNormSq432
    (actualOrdinaryAliasGaugeRecoveryFine432 step p f l)≤‖f l‖^2
  unfold actualOrdinaryAliasPotentialNormSq432 actualOrdinaryAliasGaugeRecoveryFine432
    actualOrdinaryAliasGaugeRecoveryPotential432
  simp only [Complex.normSq_eq_norm_sq,norm_mul,norm_neg,norm_div]
  rw [hG,Complex.norm_of_nonneg hg.le]
  simp_rw [mul_pow,←Finset.sum_mul]
  rw [←actualHistDeltaRealNormSum432 k hk]
  calc
    _≤g*(g*(‖f l‖/g)^2):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hμ (sq_nonneg _)) hg.le
    _=_:=by field_simp [hg.ne']; ring

def actualOrdinaryQuotientBoxMassConst432 (J:ℕ):ℝ:=
  (Real.exp 0*actualHistAliasLineConstant432 0)^(8*J)*
    (∑' z:ℤ,actualHistIntegerWeight432 z)^4

theorem actualOrdinaryQuotientBoxMass432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(hJ:1≤step.J)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    (∑l:HistAlias step.L,‖actualOrdinaryQuotientBox432 step p l‖^2)≤
      actualOrdinaryQuotientBoxMassConst432 step.J:=by
  let C:ℝ:=(Real.exp 0*actualHistAliasLineConstant432 0)^(4*step.J)
  have hC:0≤C:=by unfold C actualHistAliasLineConstant432; positivity
  calc
    _≤∑l:HistAlias step.L,C^2*(actualHistAliasWeight432 step.L step.J l)^2:=by
      apply Finset.sum_le_sum
      intro l _
      have hB:=actualHistCommonBoxAliasDecay432 step.L step.J hOdd p l 0 (by norm_num) hx
        (by intro i; simp [hr i])
      simpa [actualOrdinaryQuotientBox432,mul_pow,C] using pow_le_pow_left₀ (norm_nonneg _) hB 2
    _=C^2*(∑l:HistAlias step.L,(actualHistAliasWeight432 step.L step.J l)^2):=by rw [Finset.mul_sum]
    _≤C^2*(∑' z:ℤ,actualHistIntegerWeight432 z)^4:=
      mul_le_mul_of_nonneg_left (actualHistAliasWeightMass432 step.L step.J hJ) (sq_nonneg _)
    _=_:=by unfold C actualOrdinaryQuotientBoxMassConst432; rw [←pow_mul]; congr 2 <;> omega

theorem actualOrdinaryGaugeRecoveryCoarseBound432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(hJ:1≤step.J)(p:HistMomentum)(f:HistAlias step.L→ℂ)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    ‖actualOrdinaryAliasGaugeRecoveryCoarse432 step p f‖^2≤
      actualOrdinaryQuotientBoxMassConst432 step.J*actualOrdinaryAliasSiteNormSq432 step f:=by
  let B:=fun l=>actualOrdinaryQuotientBox432 step p l/
    actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hterm:∀l,‖B l‖^2≤(step.L:ℝ)^4*‖actualOrdinaryQuotientBox432 step p l‖^2:=by
    intro l
    let k:=histAliasMomentum step.L p l
    have hk:∀i,(k i).im=0:=by intro i; simp [k,histAliasMomentum,Complex.div_natCast_im,hr]
    have hG:=actualOrdinaryGaugeSiteSymbolNormLower432 step k hk
    unfold B
    rw [norm_div,div_pow]
    calc
      _≤‖actualOrdinaryQuotientBox432 step p l‖^2/((1/(step.L:ℝ))^2)^2:=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) hG 2)
      _=_:=by field_simp [hL.ne']; ring
  have hmass:(∑l:HistAlias step.L,‖B l‖^2)≤(step.L:ℝ)^4*actualOrdinaryQuotientBoxMassConst432 step.J:=by
    rw [←Finset.mul_sum]
    exact (Finset.sum_le_sum (fun l _=>hterm l)).trans
      (mul_le_mul_of_nonneg_left (actualOrdinaryQuotientBoxMass432 step hOdd hJ p hr hx) (by positivity))
  unfold actualOrdinaryAliasGaugeRecoveryCoarse432 actualOrdinaryAliasGaugeRecoveryPotential432 actualOrdinaryAliasSiteNormSq432
  rw [norm_neg]
  have he:(∑l:HistAlias step.L,actualOrdinaryQuotientBox432 step p l*
      (f l/actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)))=
      ∑l:HistAlias step.L,B l*f l:=by
    apply Finset.sum_congr rfl
    intro l _
    unfold B
    ring
  rw [he]
  have h0:‖∑l:HistAlias step.L,B l*f l‖≤∑l:HistAlias step.L,‖B l‖*‖f l‖:=by
    simpa [norm_mul] using norm_sum_le (Finset.univ:Finset (HistAlias step.L)) (fun l=>B l*f l)
  have h1:(∑l:HistAlias step.L,‖B l‖*‖f l‖)^2≤
      (∑l:HistAlias step.L,‖B l‖^2)*(∑l:HistAlias step.L,‖f l‖^2):=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun l _=>sq_nonneg _) (fun l _=>sq_nonneg _) (fun l _=>by ring_nf)
  have hCS:= (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans h1
  calc
    _≤(∑l:HistAlias step.L,‖B l‖^2)*(∑l:HistAlias step.L,‖f l‖^2):=hCS
    _≤_:=by
      have h:=mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg (fun l _=>sq_nonneg _))
      convert h using 1 <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryGaugeRecoveryFineBound432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryGaugeRecoveryCoarseBound432
