import ActualOrdinaryBareQRelativePhysical432

/-! The actual ordinary-only stationary before-L inverse on the
literal physical weighted alias form. All relative row estimates
come from the true actual bare H and complete Q1/X0 physical
sources. Width depends on J/stage constants, not current L.
Native source candidate; replay remains separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

def actualOrdinaryBareInverseStrip432 (J Jcur:ℕ)(κmin κcur:ℝ):ℝ:=
  let C:=actualOrdinaryBareCompletedLowerCost432 J Jcur κmin κcur
  let B:=actualQRelativeActionCost432 κcur (actualOrdinaryRowRelativeCost432 Jcur)
    (16*(actualOrdinaryBareCurvatureEntryDiffConst432 J κmin)^2)
  min (min (1/12:ℝ) (1/(Jcur+4:ℝ)))
    (min (actualBareUniformHWidth432 J κmin/4) (1/(2*C*(B+1))))

theorem actualOrdinaryBareBeforeLNormalizedInverse432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:HistMomentum)(hp:(fun i=>(p i).re)∈physicalMomentumBox)
    (hSmall:actualX0ResidueImagSize432 p≤actualOrdinaryBareInverseStrip432 J step.J κmin step.κ):
    let pR:=actualX0ResidueRealMomentum432 p
    let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
    0<actualOrdinaryBareInverseStrip432 J step.J κmin step.κ ∧
    (actualOrdinaryBareQNormalized432 steps step p pR).det≠0 ∧
      ∀f:ActualOrdinaryAliasJointIndex432 step→ℂ,
        actualAliasEuclideanNormSq432 ((actualOrdinaryBareQNormalized432 steps step p pR)⁻¹*ᵥ f)≤
          4*C^2*actualAliasEuclideanNormSq432 f:=by
  dsimp only
  let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
  let B:=actualQRelativeActionCost432 step.κ (actualOrdinaryRowRelativeCost432 step.J)
    (16*(actualOrdinaryBareCurvatureEntryDiffConst432 J κmin)^2)
  let δ:=actualX0ResidueImagSize432 p
  let w:=actualBareUniformHWidth432 J κmin
  have hC:0<C:=actualOrdinaryBareCompletedLowerCostPositive432 J step.J κmin step.κ hmin hκcur
  have hB:0≤B:=by unfold B actualQRelativeActionCost432; positivity
  obtain ⟨hw,_,_,_⟩:=actualOrdinaryBareUniformMetricAnalytic432 J steps hA hJ κmin hmin hκ
  have hW:0<actualOrdinaryBareInverseStrip432 J step.J κmin step.κ:=by
    unfold actualOrdinaryBareInverseStrip432
    exact lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨hW,?_,?_⟩
  have hδ0:0≤δ:=by unfold δ actualX0ResidueImagSize432; positivity
  have hSmall':δ≤min (min (1/12:ℝ) (1/(step.J+4:ℝ))) (min (w/4) (1/(2*C*(B+1)))):=hSmall
  have h12:δ≤1/12:=hSmall'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hJsize:actualX0ResidueDisplacementCap432 step*δ≤1:=by
    unfold actualX0ResidueDisplacementCap432
    have h:=hSmall'.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact by
      have ht:0<(step.J+4:ℝ):=by positivity
      nlinarith [(le_div_iff₀ ht).mp h]
  have hH:δ<w/2:=by
    exact (hSmall'.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
  have hRel:=actualOrdinaryBareQPhysicalRelative432 J steps hA hJ κmin hmin hκ
    step hOdd (by omega) p hp h12 hJsize hH
  have hδinv:δ≤1/(2*C*(B+1)):=hSmall'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcost:B*δ^2≤(1/(2*C))^2:=by
    have hpow:=pow_le_pow_left₀ hδ0 hδinv 2
    have h1:=mul_le_mul_of_nonneg_left hpow hB
    have hden:0<B+1:=by linarith
    have hFrac:B/(B+1)^2≤1:=by
      apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
      nlinarith [sq_nonneg B]
    calc
      _≤B*(1/(2*C*(B+1)))^2:=h1
      _=(1/(2*C))^2*(B/(B+1)^2):=by field_simp [hC.ne',hden.ne']; ring
      _≤_:=mul_le_of_le_one_right (sq_nonneg _) hFrac
  have hRelative:
      let pc:HistMomentum:=fun i=>((p i).re:ℂ)
      ∀v:ActualOrdinaryAliasJointIndex432 step→ℂ,
        actualAliasEuclideanNormSq432 ((actualOrdinaryBareQNormalized432 steps step p pc-
          actualOrdinaryBareQNormalized432 steps step pc pc)*ᵥ v)≤
          (1/(2*C))^2*actualAliasEuclideanNormSq432 v:=by
    dsimp only
    intro v
    exact (hRel v).trans (mul_le_mul_of_nonneg_right hcost (Finset.sum_nonneg (fun i _=>sq_nonneg _)))
  · exact actualOrdinaryBareQNormalizedComplexDetNonzero432 J steps hA hJ κmin hmin hκ
      step hOdd hJcur hκcur (fun i=>(p i).re) hp p hRelative
  · intro f
    exact actualOrdinaryBareQNormalizedComplexInverseBound432 J steps hA hJ κmin hmin hκ
      step hOdd hJcur hκcur (fun i=>(p i).re) hp p hRelative f

def actualOrdinaryAliasMroot432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    Matrix (ActualOrdinaryAliasJointIndex432 step) (ActualOrdinaryAliasJointIndex432 step) ℂ:=
  Matrix.diagonal (fun j=>(Real.sqrt (actualOrdinaryAliasMweight432 step p j):ℂ))

theorem actualOrdinaryAliasMrootLeftRight432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0):
    actualOrdinaryAliasMinvRoot432 step p*actualOrdinaryAliasMroot432 step p=1∧
      actualOrdinaryAliasMroot432 step p*actualOrdinaryAliasMinvRoot432 step p=1:=by
  classical
  constructor <;> ext i j <;>
    simp [actualOrdinaryAliasMinvRoot432,actualOrdinaryAliasMroot432,Matrix.mul_apply,
      Matrix.diagonal_apply,Matrix.one_apply,Finset.sum_ite_eq',Finset.sum_ite_eq]
  all_goals
    have hh:Real.sqrt (actualOrdinaryAliasMweight432 step p i)≠0:=
      (Real.sqrt_pos.mpr (actualOrdinaryAliasMweightPositive432 step p hr i)).ne'
    by_cases h:i=j <;> simp [h,hh] <;> field_simp [hh]

theorem actualOrdinaryBareQFormInverseRebind432 (steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(p pR:HistMomentum)(hr:∀i,(pR i).im=0)
    (hdet:(actualOrdinaryBareQNormalized432 steps step p pR).det≠0):
    (actualOrdinaryBareQForm432 steps step p).det≠0 ∧
      (actualOrdinaryBareQNormalized432 steps step p pR)⁻¹=
        actualOrdinaryAliasMroot432 step pR*(actualOrdinaryBareQForm432 steps step p)⁻¹*
          actualOrdinaryAliasMroot432 step pR:=by
  let Q:=actualOrdinaryBareQForm432 steps step p
  let W:=actualOrdinaryAliasMinvRoot432 step pR
  let R:=actualOrdinaryAliasMroot432 step pR
  let N:=actualOrdinaryBareQNormalized432 steps step p pR
  have hLR:=actualOrdinaryAliasMrootLeftRight432 step pR hr
  have hQ:Q.det≠0:=by
    intro hQ0
    have hh:N.det=0:=by unfold N actualOrdinaryBareQNormalized432; rw [Matrix.det_mul,Matrix.det_mul,hQ0,mul_zero,zero_mul]
    exact hdet hh
  refine ⟨hQ,?_⟩
  have hprod:N*(R*Q⁻¹*R)=1:=by
    unfold N actualOrdinaryBareQNormalized432
    simp only [Matrix.mul_assoc]
    change W*(Q*(W*(R*(Q⁻¹*R))))=1
    rw [←Matrix.mul_assoc W R,hLR.1,Matrix.one_mul,←Matrix.mul_assoc Q Q⁻¹,
      Matrix.mul_nonsing_inv _ hQ.isUnit,Matrix.one_mul,hLR.1]
  calc
    _=N⁻¹*1:=by rw [Matrix.mul_one]
    _=N⁻¹*(N*(R*Q⁻¹*R)):=by rw [hprod]
    _=_:=by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hdet.isUnit,Matrix.one_mul]

theorem actualOrdinaryBareBeforeLPhysicalFormInverse432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:HistMomentum)(hp:(fun i=>(p i).re)∈physicalMomentumBox)
    (hSmall:actualX0ResidueImagSize432 p≤actualOrdinaryBareInverseStrip432 J step.J κmin step.κ):
    let pR:=actualX0ResidueRealMomentum432 p
    let C:=actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ
    0<actualOrdinaryBareInverseStrip432 J step.J κmin step.κ ∧
    (actualOrdinaryBareQForm432 steps step p).det≠0 ∧
      ∀f:ActualOrdinaryAliasJointIndex432 step→ℂ,
        actualAliasEuclideanNormSq432 ((actualOrdinaryAliasMroot432 step pR*
          (actualOrdinaryBareQForm432 steps step p)⁻¹*actualOrdinaryAliasMroot432 step pR)*ᵥf)≤
          4*C^2*actualAliasEuclideanNormSq432 f:=by
  dsimp only
  obtain ⟨hw,hd,hb⟩:=actualOrdinaryBareBeforeLNormalizedInverse432 J steps hA hJ κmin hmin hκ
    step hOdd hJcur hκcur p hp hSmall
  obtain ⟨hQ,hEq⟩:=actualOrdinaryBareQFormInverseRebind432 steps step p (actualX0ResidueRealMomentum432 p)
    (by intro i; simp [actualX0ResidueRealMomentum432]) hd
  exact ⟨hw,hQ,fun f=>by rw [←hEq]; exact hb f⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareBeforeLPhysicalFormInverse432
