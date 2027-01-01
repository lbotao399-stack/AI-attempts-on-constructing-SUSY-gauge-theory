import ActualOrdinaryPhysicalAliasXGauge432

/-! Actual finite Laurent fibre gauge completion L0 R=G.
The physical X identity is the literal all-pair/ordered sample
telescoping just proved; the remaining scalar polynomial uses
exactly the four original T powers. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinaryAliasL0Gauge432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (u:HistAlias step.L→ℂ)(l:HistAlias step.L)
    (hG:actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)≠0):
    actualOrdinaryL0ScalarAliasMode432 step p (actualOrdinaryAliasGaugeFine432 step p u)
      (actualOrdinaryAliasGaugeCoarse432 step p u) l=
      actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)*u l:=by
  unfold actualOrdinaryL0ScalarAliasMode432
  rw [congrFun (actualOrdinaryAliasXGauge432 step p u) l]
  have hR:(∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*
      actualOrdinaryAliasGaugeFine432 step p u l i)=
      histDelta (histAliasMomentum step.L p l)*u l:=by
    unfold actualOrdinaryAliasGaugeFine432 histDelta histQstar
    simp_rw [←mul_assoc,neg_mul_neg]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hR]
  let g:=actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)
  let μ2:ℂ:=(1/(step.L:ℂ))^2
  have he:g=μ2+histDelta (histAliasMomentum step.L p l):=
    actualOrdinaryGaugeSiteSymbolDelta432 step _
  unfold actualOrdinarySiteAliasTau432
  change (∑i:Fin 4,(μ2/g)^i.val)*(histDelta (histAliasMomentum step.L p l)*u l)+
    μ2*(μ2/g)^3*u l=g*u l
  rw [show histDelta (histAliasMomentum step.L p l)=g-μ2 by linear_combination -he]
  simp [Fin.sum_univ_four]
  field_simp [hG] <;> ring

theorem actualOrdinaryRouteCoeffAdd432 (p:HistMomentum)(a b:Fin 4→ℂ)(r:List Step):
    actualPhysicalRouteWaveCoeff432 p (a+b) r=
      actualPhysicalRouteWaveCoeff432 p a r+actualPhysicalRouteWaveCoeff432 p b r:=by
  induction r with
  | nil=>simp [actualPhysicalRouteWaveCoeff432]
  | cons s r ih=>
    rw [actualPhysicalRouteWaveCoeff432,actualPhysicalRouteWaveCoeff432,actualPhysicalRouteWaveCoeff432,ih]
    cases s <;> simp [actualPhysicalStepAmplitude432,mul_add] <;> ring

theorem actualOrdinaryPairLaurentAdd432 {I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (lift:I→LiftVector)(p:HistMomentum)(a b:Fin 4→ℂ)(i:I):
    actualPhysicalPairLaurent432 lift p (a+b) i=
      actualPhysicalPairLaurent432 lift p a i+actualPhysicalPairLaurent432 lift p b i:=by
  unfold actualPhysicalPairLaurent432
  simp_rw [actualOrdinaryRouteCoeffAdd432,mul_add,Finset.sum_add_distrib]
  ring

theorem actualRectangleCenteredPairAdd432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a b:Fin 4→ℂ)(r:HistAlias step.L):
    actualRectangleCenteredPairMode432 step p (a+b) r=
      actualRectangleCenteredPairMode432 step p a r+actualRectangleCenteredPairMode432 step p b r:=by
  unfold actualRectangleCenteredPairMode432
  simp_rw [actualOrdinaryPairLaurentAdd432,Finset.sum_add_distrib]
  ring

theorem actualOrdinaryAliasXAdd432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a b:HistAlias step.L→Fin 4→ℂ)(χ ξ:ℂ):
    actualPhysicalX0AliasMode432 step p (a+b) (χ+ξ)=
      actualPhysicalX0AliasMode432 step p a χ+actualPhysicalX0AliasMode432 step p b ξ:=by
  funext l
  unfold actualPhysicalX0AliasMode432 actualPhysicalResidueAnalysis432 actualPhysicalX0ResidueMode432
  simp_rw [Pi.add_apply,actualRectangleCenteredPairAdd432,Finset.sum_add_distrib,mul_add,mul_sub]
  simp_rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem actualOrdinaryAliasL0Add432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a b:HistAlias step.L→Fin 4→ℂ)(χ ξ:ℂ):
    actualOrdinaryL0ScalarAliasMode432 step p (a+b) (χ+ξ)=
      actualOrdinaryL0ScalarAliasMode432 step p a χ+actualOrdinaryL0ScalarAliasMode432 step p b ξ:=by
  funext l
  unfold actualOrdinaryL0ScalarAliasMode432
  rw [actualOrdinaryAliasXAdd432]
  simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring

theorem actualOrdinaryQuotientGaugeRecoveryExact432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (hr:∀i,(p i).im=0):
    let v:=actualOrdinaryQuotientFine432 step p a χ
    let ξ:=actualOrdinaryQuotientCoarse432 step p a χ
    let f:=actualOrdinaryL0ScalarAliasMode432 step p v ξ-
      actualOrdinaryL0ScalarAliasMode432 step p a χ
    v-a=actualOrdinaryAliasGaugeRecoveryFine432 step p f ∧
      ξ-χ=actualOrdinaryAliasGaugeRecoveryCoarse432 step p f:=by
  dsimp only
  let u:=actualOrdinaryQuotientPotential432 step p a χ
  let v:=actualOrdinaryQuotientFine432 step p a χ
  let ξ:=actualOrdinaryQuotientCoarse432 step p a χ
  let f:=actualOrdinaryL0ScalarAliasMode432 step p v ξ-actualOrdinaryL0ScalarAliasMode432 step p a χ
  have hv:v=a+actualOrdinaryAliasGaugeFine432 step p u:=by
    funext l i
    unfold v u actualOrdinaryQuotientFine432 actualOrdinaryAliasGaugeFine432
    simp; ring
  have hξ:ξ=χ+actualOrdinaryAliasGaugeCoarse432 step p u:=by
    unfold ξ u actualOrdinaryQuotientCoarse432 actualOrdinaryAliasGaugeCoarse432
    ring
  have hg(l:HistAlias step.L):
      actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)≠0:=
    actualOrdinaryGaugeSiteSymbolRealNonzero432 step _ (by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr])
  have hf(l:HistAlias step.L):f l=actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)*u l:=by
    unfold f
    rw [hv,hξ,actualOrdinaryAliasL0Add432]
    simp [actualOrdinaryAliasL0Gauge432 step p u l (hg l)]
  have hU:actualOrdinaryAliasGaugeRecoveryPotential432 step p f=u:=by
    funext l
    unfold actualOrdinaryAliasGaugeRecoveryPotential432
    rw [hf]
    field_simp [hg l]
  constructor
  · rw [hv]
    unfold actualOrdinaryAliasGaugeRecoveryFine432
    rw [hU]
    abel
  · rw [hξ]
    unfold actualOrdinaryAliasGaugeRecoveryCoarse432
    rw [hU]
    abel

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientGaugeRecoveryExact432
