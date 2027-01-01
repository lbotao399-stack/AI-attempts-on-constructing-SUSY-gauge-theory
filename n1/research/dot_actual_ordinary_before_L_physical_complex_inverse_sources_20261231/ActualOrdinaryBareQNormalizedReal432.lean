import ActualOrdinaryBareQFormRealEnergy432

/-! Actual physical half-weight normalizes the literal Q form.
The resulting real coercivity is the exact source already bound
to the physical quotient. The normalization uses M_form with
one L^4 cell factor, not the physical operator D^-1 Qform. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

def actualAliasEuclideanNormSq432 {I:Type}[Fintype I](v:I→ℂ):ℝ:=∑i:I,‖v i‖^2

theorem actualOrdinaryAliasMweightNormRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    (∑j:ActualOrdinaryAliasJointIndex432 step,actualOrdinaryAliasMweight432 step p j*‖v j‖^2)=
      actualOrdinaryAliasJointNormSq432 step p (fun l i=>v (.inl(l,i))) (v (.inr ())) :=by
  unfold actualOrdinaryAliasJointNormSq432 actualOrdinaryAliasWeightedFine432
    actualOrdinaryAliasPotentialNormSq432
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [actualOrdinaryAliasMweight432,Sum.elim_inl,Sum.elim_inr,
    Complex.normSq_eq_norm_sq]
  simp_rw [actualOrdinaryGaugeSiteSymbolReal432 step _ (by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]),
    Complex.ofReal_re,←Finset.mul_sum]
  simp [mul_assoc,add_comm]

theorem actualOrdinaryAliasMinvRootRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ)(j:ActualOrdinaryAliasJointIndex432 step):
    (actualOrdinaryAliasMinvRoot432 step p *ᵥ v) j=
      ((1/Real.sqrt (actualOrdinaryAliasMweight432 step p j)):ℂ)*v j:=by
  classical
  simp [actualOrdinaryAliasMinvRoot432,Matrix.mulVec,dotProduct,Matrix.diagonal_apply]

theorem actualOrdinaryAliasMinvRootNorm432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    let w:=actualOrdinaryAliasMinvRoot432 step p *ᵥ v
    actualOrdinaryAliasJointNormSq432 step p (fun l i=>w (.inl(l,i))) (w (.inr ()))=
      actualAliasEuclideanNormSq432 v:=by
  dsimp only
  rw [←actualOrdinaryAliasMweightNormRead432 step p hr]
  unfold actualAliasEuclideanNormSq432
  apply Finset.sum_congr rfl
  intro j _
  rw [actualOrdinaryAliasMinvRootRead432,norm_mul,Complex.norm_real,
    abs_of_nonneg (by positivity),mul_pow,div_pow,one_pow,
    Real.sq_sqrt (actualOrdinaryAliasMweightPositive432 step p hr j).le]
  field_simp [(actualOrdinaryAliasMweightPositive432 step p hr j).ne'] <;> ring

theorem actualOrdinaryAliasMinvRootPair432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (u v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    actualOrdinaryAliasPair432 u (actualOrdinaryAliasMinvRoot432 step p *ᵥ v)=
      actualOrdinaryAliasPair432 (actualOrdinaryAliasMinvRoot432 step p *ᵥ u) v:=by
  unfold actualOrdinaryAliasPair432
  apply Finset.sum_congr rfl
  intro j _
  rw [actualOrdinaryAliasMinvRootRead432,actualOrdinaryAliasMinvRootRead432,map_mul]
  simp
  ring

theorem actualOrdinaryBareQNormalizedRealCoercive432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:1≤step.J)(hκcur:0<step.κ)
    (p:Momentum)(hp:p∈physicalMomentumBox)(v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    let pc:HistMomentum:=fun i=>(p i:ℂ)
    actualAliasEuclideanNormSq432 v≤
      actualOrdinaryBareCompletedLowerCost432 J step.J κmin step.κ*
        (actualOrdinaryAliasPair432 v
          (actualOrdinaryBareQNormalized432 steps step pc pc *ᵥ v)).re:=by
  dsimp only
  let pc:HistMomentum:=fun i=>(p i:ℂ)
  let w:=actualOrdinaryAliasMinvRoot432 step pc *ᵥ v
  have hr:∀i,(pc i).im=0:=by intro i; simp [pc]
  have h:=actualOrdinaryBareCompletedRealFiberBound432 J steps hA hJ κmin hmin hκ
    step hOdd hJcur hκcur p hp (fun l i=>w (.inl(l,i))) (w (.inr ()))
  rw [actualOrdinaryAliasMinvRootNorm432 step pc hr v] at h
  rw [←actualOrdinaryBareQFormRealEnergy432 steps step hOdd pc hr w] at h
  unfold actualOrdinaryBareQNormalized432
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,actualOrdinaryAliasMinvRootPair432]
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareQNormalizedRealCoercive432
