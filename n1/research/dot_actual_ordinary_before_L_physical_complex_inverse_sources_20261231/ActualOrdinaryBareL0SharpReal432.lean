import ActualOrdinaryBareQFormReality432

/-! The actual L0 analytic sharp is the physical Hermitian
adjoint on real momentum, with exact alias reversal. Complete
pair/ordered mean reality and inverse residue phase preserve
the one coarse χ contribution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualAliasPhysicalReverseConj432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(l r:HistAlias step.L):
    actualAliasPhysicalPhase432 step.L (-p) (actualOrdinaryNegativeAlias step l) r=
      star (actualAliasPhysicalPhase432 step.L p l r):=by
  unfold actualAliasPhysicalPhase432
  rw [actualOrdinaryAliasReverseMomentum432 step hOdd,←Complex.exp_conj]
  have hk:∀i,star (histAliasMomentum step.L p l i)=histAliasMomentum step.L p l i:=by
    intro i; apply Complex.ext <;> simp [histAliasMomentum,Complex.div_natCast_im,hr i]
  congr 1
  simp [Pi.neg_apply,map_mul,map_sum,hk,Complex.conj_I,Finset.mul_sum,←Finset.sum_neg_distrib]

theorem actualPhysicalX0ResidueReverseConj432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (r:HistAlias step.L):
    actualPhysicalX0ResidueMode432 step (-p)
      (fun l i=>star (a (actualOrdinaryNegativeAlias step l) i)) (star χ) r=
      star (actualPhysicalX0ResidueMode432 step p a χ r):=by
  unfold actualPhysicalX0ResidueMode432
  rw [←(actualOrdinaryNegativeAliasEquiv432 step).sum_comp]
  have hneg(l:HistAlias step.L):actualOrdinaryNegativeAlias step (actualOrdinaryNegativeAlias step l)=l:=
    (actualOrdinaryNegativeAliasEquiv432 step).left_inv l
  simp_rw [actualOrdinaryAliasReverseMomentum432 step hOdd,hneg]
  have hk(l:HistAlias step.L):∀i,(histAliasMomentum step.L p l i).im=0:=by
    intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
  simp [actualRectangleCenteredPairConj432 step _ (hk _),map_sub,map_sum]

theorem actualPhysicalX0AliasReverseConj432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (l:HistAlias step.L):
    actualPhysicalX0AliasMode432 step (-p)
      (fun h i=>star (a (actualOrdinaryNegativeAlias step h) i)) (star χ)
      (actualOrdinaryNegativeAlias step l)=star (actualPhysicalX0AliasMode432 step p a χ l):=by
  unfold actualPhysicalX0AliasMode432 actualPhysicalResidueAnalysis432
  simp_rw [actualAliasPhysicalReverseConj432 step hOdd p hr,
    actualPhysicalX0ResidueReverseConj432 step hOdd p hr]
  simp [map_mul,map_sum,map_inv₀]

theorem actualOrdinaryAliasTauReverseConj432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(l:HistAlias step.L):
    actualOrdinarySiteAliasTau432 step (-p) (actualOrdinaryNegativeAlias step l)=
      star (actualOrdinarySiteAliasTau432 step p l):=by
  unfold actualOrdinarySiteAliasTau432
  rw [actualOrdinaryAliasReverseMomentum432 step hOdd]
  simp_rw [actualOrdinaryGaugeSiteSymbolDelta432,actualHistDeltaEven432]
  have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by
    intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
  rw [actualOrdinaryAliasDeltaReal432 _ hk]
  simp

theorem actualOrdinaryL0ScalarAliasReverseConj432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (l:HistAlias step.L):
    actualOrdinaryL0ScalarAliasMode432 step (-p)
      (fun h i=>star (a (actualOrdinaryNegativeAlias step h) i)) (star χ)
      (actualOrdinaryNegativeAlias step l)=star (actualOrdinaryL0ScalarAliasMode432 step p a χ l):=by
  unfold actualOrdinaryL0ScalarAliasMode432
  rw [actualPhysicalX0AliasReverseConj432 step hOdd p hr]
  simp_rw [actualOrdinaryAliasTauReverseConj432 step hOdd p hr,
    actualOrdinaryAliasReverseMomentum432 step hOdd,neg_neg]
  have hneg:actualOrdinaryNegativeAlias step (actualOrdinaryNegativeAlias step l)=l:=
    (actualOrdinaryNegativeAliasEquiv432 step).left_inv l
  rw [hneg]
  have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
  simp_rw [←actualHistQStarReal432 _ hk]
  simp [histQstar,map_mul,map_add,map_sum,map_pow,map_neg]

theorem actualOrdinaryAliasL0SharpReal432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p:HistMomentum)(hr:∀i,(p i).im=0):
    actualOrdinaryAliasL0Sharp432 step p=(actualOrdinaryAliasL0Matrix432 step p)ᴴ:=by
  classical
  ext j l
  unfold actualOrdinaryAliasL0Sharp432 actualOrdinaryAliasL0Matrix432
  rw [Matrix.conjTranspose_apply]
  have hu:(fun h d=>actualOrdinaryAliasUnit432 step (actualOrdinaryAliasJointNeg432 step j) (.inl (h,d)))=
      fun h d=>star (actualOrdinaryAliasUnit432 step j (.inl (actualOrdinaryNegativeAlias step h,d))):=by
    funext h d
    rcases j with j|j <;> simp [actualOrdinaryAliasUnit432,actualOrdinaryAliasJointNeg432]
    have hn:(actualOrdinaryNegativeAlias step h=j.1)↔h=actualOrdinaryNegativeAlias step j.1:=
      ⟨fun h'=>by rw [←h']; exact ((actualOrdinaryNegativeAliasEquiv432 step).left_inv h).symm,
        fun h'=>by rw [h']; exact (actualOrdinaryNegativeAliasEquiv432 step).left_inv j.1⟩
    simp [hn,eq_comm]
  have hc:actualOrdinaryAliasUnit432 step (actualOrdinaryAliasJointNeg432 step j) (.inr ())=
      star (actualOrdinaryAliasUnit432 step j (.inr ())):=by
    rcases j with j|j <;> simp [actualOrdinaryAliasUnit432,actualOrdinaryAliasJointNeg432]
  rw [hu,hc,actualOrdinaryL0ScalarAliasReverseConj432 step hOdd p hr]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasL0SharpReal432
