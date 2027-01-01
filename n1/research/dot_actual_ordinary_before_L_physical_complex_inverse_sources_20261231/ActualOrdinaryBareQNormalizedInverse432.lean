import ActualOrdinaryBareQNormalizedReal432

/-! Finite actual normalized form inverse receiver. Avoids an
unweighted matrix norm or dimension-dependent Frobenius bound.
The sole remaining analytic input is the precise actual relative
complex difference estimate in these same unit-column rows. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

theorem actualAliasPairCauchySquare432 {I:Type}[Fintype I](u v:I→ℂ):
    (actualOrdinaryAliasPair432 u v).re^2≤
      actualAliasEuclideanNormSq432 u*actualAliasEuclideanNormSq432 v:=by
  have h0:|(actualOrdinaryAliasPair432 u v).re|≤‖actualOrdinaryAliasPair432 u v‖:=
    Complex.abs_re_le_norm _
  unfold actualOrdinaryAliasPair432 at h0
  have h1:‖∑i:I,star (u i)*v i‖≤∑i:I,‖u i‖*‖v i‖:=by
    simpa [norm_mul,norm_star] using norm_sum_le (Finset.univ:Finset I) (fun i=>star (u i)*v i)
  have h2:(∑i:I,‖u i‖*‖v i‖)^2≤
      (∑i:I,‖u i‖^2)*(∑i:I,‖v i‖^2):=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (fun i _=>sq_nonneg _) (fun i _=>sq_nonneg _) (fun i _=>by ring_nf)
  unfold actualOrdinaryAliasPair432 actualAliasEuclideanNormSq432
  simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (h0.trans h1) 2).trans h2

theorem actualAliasNormSqAdd432 {I:Type}[Fintype I](u v:I→ℂ):
    actualAliasEuclideanNormSq432 (u+v)≤
      2*actualAliasEuclideanNormSq432 u+2*actualAliasEuclideanNormSq432 v:=by
  unfold actualAliasEuclideanNormSq432
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖u i‖-‖v i‖)])

theorem actualAliasNormSqZero432 {I:Type}[Fintype I](v:I→ℂ):
    actualAliasEuclideanNormSq432 v=0→v=0:=by
  intro h
  funext i
  have hi:‖v i‖^2≤actualAliasEuclideanNormSq432 v:=
    Finset.single_le_sum (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [h] at hi
  have hz:‖v i‖=0:=by nlinarith [norm_nonneg (v i)]
  exact norm_eq_zero.mp hz

theorem actualOrdinaryBareCompletedLowerCostPositive432 (J Jcur:ℕ)(κmin κcur:ℝ)
    (hmin:0<κmin)(hcur:0<κcur):
    0<actualOrdinaryBareCompletedLowerCost432 J Jcur κmin κcur:=by
  unfold actualOrdinaryBareCompletedLowerCost432 actualOrdinaryRecoverySquareConst432
    actualOrdinaryCompletionUpperConst432 actualOrdinaryFiberQuotientNoiseConst432
    actualOrdinaryBareFiberQuotientFineConst432 actualOrdinaryPrincipalMomentumPrice432
    actualOrdinaryQuotientFilterMassConst432 actualOrdinaryQuotientBoxMassConst432
    actualX0AliasBeforeLConst432 actualBareUniformMetricLower432
  have hc:=actualOrdinaryPrincipalFilterConstPositive432 Jcur
  have hG:=actualBareUniformGhatUpperPositive432 J κmin hmin
  have hH:=actualBareUniformHScalarUpperPositive432 J κmin hmin
  positivity

theorem actualOrdinaryBareQNormalizedRealActionLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:Momentum)(hp:p∈physicalMomentumBox)(v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    let pc:HistMomentum:=fun i=>(p i:ℂ)
    actualAliasEuclideanNormSq432 v≤(actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ)^2*
      actualAliasEuclideanNormSq432 (actualOrdinaryBareQNormalized432 steps step pc pc*ᵥ v):=by
  dsimp only
  let pc:HistMomentum:=fun i=>(p i:ℂ)
  let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
  let w:=actualOrdinaryBareQNormalized432 steps step pc pc*ᵥ v
  let m:=actualAliasEuclideanNormSq432 v
  have hC:0<C:=actualOrdinaryBareCompletedLowerCostPositive432 J step.J κmin step.κ hmin hκcur
  have hm:0≤m:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hw:0≤actualAliasEuclideanNormSq432 w:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have h0:m≤C*(actualOrdinaryAliasPair432 v w).re:=
    actualOrdinaryBareQNormalizedRealCoercive432 J steps hA hJ κmin hmin hκ step hOdd hJcur hκcur p hp v
  by_cases hz:m=0
  · rw [hz]; positivity
  · have hp':0<m:=lt_of_le_of_ne hm (Ne.symm hz)
    have hs: m^2≤(C*(actualOrdinaryAliasPair432 v w).re)^2:=pow_le_pow_left₀ hm h0 2
    have hCS:=actualAliasPairCauchySquare432 v w
    have h2:m*m≤m*(C^2*actualAliasEuclideanNormSq432 w):=by
      nlinarith [hs,mul_le_mul_of_nonneg_left hCS (sq_nonneg C)]
    exact le_of_mul_le_mul_left h2 hp'

/-- Exact actual complex inverse receiver with the physical
relative difference premise. The premise is the named
before-L estimate on this literal Q_form, not a selected Csym
or an arbitrary abstract family. -/
theorem actualOrdinaryBareQNormalizedComplexActionLower432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:Momentum)(hp:p∈physicalMomentumBox)(q:HistMomentum)
    (hRelative:
      let pc:HistMomentum:=fun i=>(p i:ℂ)
      let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
      ∀v:ActualOrdinaryAliasJointIndex432 step→ℂ,
        actualAliasEuclideanNormSq432 ((actualOrdinaryBareQNormalized432 steps step q pc-
          actualOrdinaryBareQNormalized432 steps step pc pc)*ᵥ v)≤
          (1/(2*C))^2*actualAliasEuclideanNormSq432 v)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    let pc:HistMomentum:=fun i=>(p i:ℂ)
    actualAliasEuclideanNormSq432 v≤
      4*(actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ)^2*
        actualAliasEuclideanNormSq432 (actualOrdinaryBareQNormalized432 steps step q pc*ᵥ v):=by
  dsimp only
  let pc:HistMomentum:=fun i=>(p i:ℂ)
  let A:=actualOrdinaryBareQNormalized432 steps step pc pc
  let B:=actualOrdinaryBareQNormalized432 steps step q pc
  let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
  let m:=actualAliasEuclideanNormSq432 v
  have hC:0<C:=actualOrdinaryBareCompletedLowerCostPositive432 J step.J κmin step.κ hmin hκcur
  have hA':m≤C^2*actualAliasEuclideanNormSq432 (A*ᵥv):=
    actualOrdinaryBareQNormalizedRealActionLower432 J steps hA hJ κmin hmin hκ step hOdd hJcur hκcur p hp v
  have hRel:=hRelative v
  change actualAliasEuclideanNormSq432 ((B-A)*ᵥ v)≤(1/(2*C))^2*m at hRel
  have he:A*ᵥv=B*ᵥv+ -((B-A)*ᵥv):=by rw [Matrix.sub_mulVec]; abel
  have hb:=actualAliasNormSqAdd432 (B*ᵥv) (-((B-A)*ᵥv))
  rw [←he] at hb
  have hb':actualAliasEuclideanNormSq432 (A*ᵥv)≤
      2*actualAliasEuclideanNormSq432 (B*ᵥv)+2*actualAliasEuclideanNormSq432 ((B-A)*ᵥv):=by
    simpa [actualAliasEuclideanNormSq432,Pi.neg_apply,norm_neg] using hb
  have hsmall:C^2*(1/(2*C))^2=1/4:=by field_simp [hC.ne']; ring
  have h1:=mul_le_mul_of_nonneg_left hb' (sq_nonneg C)
  have h2:=mul_le_mul_of_nonneg_left hRel (sq_nonneg C)
  rw [←mul_assoc,hsmall] at h2
  nlinarith [hA',h1,h2]

theorem actualOrdinaryBareQNormalizedComplexDetNonzero432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:Momentum)(hp:p∈physicalMomentumBox)(q:HistMomentum)
    (hRelative:
      let pc:HistMomentum:=fun i=>(p i:ℂ)
      let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
      ∀v:ActualOrdinaryAliasJointIndex432 step→ℂ,
        actualAliasEuclideanNormSq432 ((actualOrdinaryBareQNormalized432 steps step q pc-
          actualOrdinaryBareQNormalized432 steps step pc pc)*ᵥ v)≤
          (1/(2*C))^2*actualAliasEuclideanNormSq432 v):
    (actualOrdinaryBareQNormalized432 steps step q (fun i=>(p i:ℂ))).det≠0:=by
  intro hz
  obtain ⟨v,hv,hv0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have h:=actualOrdinaryBareQNormalizedComplexActionLower432 J steps hA hJ κmin hmin hκ
    step hOdd hJcur hκcur p hp q hRelative v
  rw [hv0] at h
  simp [actualAliasEuclideanNormSq432] at h
  exact hv (actualAliasNormSqZero432 v (le_antisymm h (Finset.sum_nonneg (fun i _=>sq_nonneg _))))

theorem actualOrdinaryBareQNormalizedComplexInverseBound432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:Momentum)(hp:p∈physicalMomentumBox)(q:HistMomentum)
    (hRelative:
      let pc:HistMomentum:=fun i=>(p i:ℂ)
      let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
      ∀v:ActualOrdinaryAliasJointIndex432 step→ℂ,
        actualAliasEuclideanNormSq432 ((actualOrdinaryBareQNormalized432 steps step q pc-
          actualOrdinaryBareQNormalized432 steps step pc pc)*ᵥ v)≤
          (1/(2*C))^2*actualAliasEuclideanNormSq432 v)
    (f:ActualOrdinaryAliasJointIndex432 step→ℂ):
    let pc:HistMomentum:=fun i=>(p i:ℂ)
    let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
    actualAliasEuclideanNormSq432 ((actualOrdinaryBareQNormalized432 steps step q pc)⁻¹*ᵥ f)≤
      4*C^2*actualAliasEuclideanNormSq432 f:=by
  dsimp only
  let B:=actualOrdinaryBareQNormalized432 steps step q (fun i=>(p i:ℂ))
  have hd:B.det≠0:=actualOrdinaryBareQNormalizedComplexDetNonzero432 J steps hA hJ κmin hmin hκ
    step hOdd hJcur hκcur p hp q hRelative
  have h:=actualOrdinaryBareQNormalizedComplexActionLower432 J steps hA hJ κmin hmin hκ
    step hOdd hJcur hκcur p hp q hRelative (B⁻¹*ᵥ f)
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hd.isUnit,Matrix.one_mulVec] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareQNormalizedComplexInverseBound432
