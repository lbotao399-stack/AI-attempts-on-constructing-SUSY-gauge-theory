import ActualOrdinaryBarePhysicalQForm432

/-! Actual real-momentum sharp for the literal ordinary alias
source. Reverse physical alias l↦L−1−l, real lifted path
coefficients and true same normalized frame/samples. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix

theorem actualOrdinaryAliasReverseMomentum432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p:HistMomentum)(l:HistAlias step.L):
    histAliasMomentum step.L (-p) (actualOrdinaryNegativeAlias step l)=
      -histAliasMomentum step.L p l:=by
  funext i
  have hl:(l i).val<step.L:=(l i).isLt
  have he:((actualOrdinaryNegativeAlias step l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)=
      -(((l i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)):=by
    unfold actualOrdinaryNegativeAlias
    simp only
    omega
  unfold histAliasMomentum
  simp only [Pi.neg_apply]
  have hc:=congrArg (fun x:ℤ=>(x:ℂ)) he
  push_cast at hc
  rw [hc]
  ring

theorem actualPhysicalRouteWaveConj432 (k:HistMomentum)(hr:∀i,(k i).im=0)
    (a:Fin 4→ℂ)(r:List Step):
    actualPhysicalRouteWaveCoeff432 (-k) (fun i=>star (a i)) r=
      star (actualPhysicalRouteWaveCoeff432 k a r):=by
  induction r with
  | nil=>simp [actualPhysicalRouteWaveCoeff432]
  | cons s r ih=>
    rw [actualPhysicalRouteWaveCoeff432,actualPhysicalRouteWaveCoeff432,ih,map_add,map_mul]
    have hk:∀i,star (k i)=k i:=by
      intro i; apply Complex.ext <;> simp [hr i]
    cases s <;>
      simp [actualPhysicalStepAmplitude432,actualPhysicalStepPhase432,←Complex.exp_conj,
        map_mul,map_neg,hk,Complex.conj_I,Pi.neg_apply,neg_mul,mul_neg]

theorem actualPhysicalPairLaurentConj432 {I:Type}[Fintype I][Nonempty I][DecidableEq I]
    (lift:I→LiftVector)(k:HistMomentum)(hr:∀i,(k i).im=0)(a:Fin 4→ℂ)(i:I):
    actualPhysicalPairLaurent432 lift (-k) (fun j=>star (a j)) i=
      star (actualPhysicalPairLaurent432 lift k a i):=by
  unfold actualPhysicalPairLaurent432
  have hk:∀j,star (k j)=k j:=by intro j; apply Complex.ext <;> simp [hr j]
  simp [actualPhysicalRouteWaveConj432 k hr,←Complex.exp_conj,map_mul,map_sum,hk,
    Complex.conj_I,Pi.neg_apply,Finset.mul_sum,←Finset.sum_neg_distrib]

theorem actualRectangleCenteredPairConj432 (step:ActualOrdinaryHistoryStep)(k:HistMomentum)
    (hr:∀i,(k i).im=0)(a:Fin 4→ℂ)(r:HistAlias step.L):
    actualRectangleCenteredPairMode432 step (-k) (fun j=>star (a j)) r=
      star (actualRectangleCenteredPairMode432 step k a r):=by
  unfold actualRectangleCenteredPairMode432
  simp [actualPhysicalPairLaurentConj432 _ k hr,map_sub,map_mul,map_sum]

theorem actualOrdinaryAliasNoiseConj432 (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(i:Fin 4):
    actualOrdinaryAliasNoiseMode432 step (-p)
      (fun l j=>star (a (actualOrdinaryNegativeAlias step l) j)) (star χ) i=
      star (actualOrdinaryAliasNoiseMode432 step p a χ i):=by
  unfold actualOrdinaryAliasNoiseMode432
  rw [←(actualOrdinaryNegativeAliasEquiv432 step).sum_comp]
  have hneg(l:HistAlias step.L):actualOrdinaryNegativeAlias step (actualOrdinaryNegativeAlias step l)=l:=
    (actualOrdinaryNegativeAliasEquiv432 step).left_inv l
  simp_rw [actualOrdinaryAliasReverseMomentum432 step hOdd,hneg]
  have hk(l:HistAlias step.L):∀j,(histAliasMomentum step.L p l j).im=0:=by
    intro j; simp [histAliasMomentum,Complex.div_natCast_im,hr]
  have hf(l:HistAlias step.L):
      histFilter step.L step.J (-(histAliasMomentum step.L p l)) i=
        star (histFilter step.L step.J (histAliasMomentum step.L p l) i):=by
    unfold histFilter histBox histLine actualHistBoxCoord432
    have he:∀j,star (histAliasMomentum step.L p l j)=histAliasMomentum step.L p l j:=by
      intro j; apply Complex.ext <;> simp [hk l j]
    simp [map_mul,map_pow,map_prod,map_sum,←Complex.exp_conj,he,Complex.conj_I,Pi.neg_apply,
      neg_mul,mul_neg]
  have hq:histQ (-p) i=star (histQ p i):=actualHistQStarReal432 p hr i
  simp [hf,hq,map_sub,map_mul,map_sum]

theorem actualOrdinaryAliasNoiseSharpReal432 (step:ActualOrdinaryHistoryStep)
    (hOdd:step.L%2=1)(p:HistMomentum)(hr:∀i,(p i).im=0):
    actualOrdinaryAliasNoiseSharp432 step p=(actualOrdinaryAliasNoiseMatrix432 step p)ᴴ:=by
  classical
  ext j i
  unfold actualOrdinaryAliasNoiseSharp432 actualOrdinaryAliasNoiseMatrix432
  rw [Matrix.conjTranspose_apply]
  have hu:(fun l d=>actualOrdinaryAliasUnit432 step (actualOrdinaryAliasJointNeg432 step j) (.inl (l,d)))=
      fun l d=>star (actualOrdinaryAliasUnit432 step j (.inl (actualOrdinaryNegativeAlias step l,d))):=by
    funext l d
    rcases j with j|j <;> simp [actualOrdinaryAliasUnit432,actualOrdinaryAliasJointNeg432]
    have hn:(actualOrdinaryNegativeAlias step l=j.1)↔l=actualOrdinaryNegativeAlias step j.1:=
      ⟨fun h=>by rw [←h]; exact ((actualOrdinaryNegativeAliasEquiv432 step).left_inv l).symm,
        fun h=>by rw [h]; exact (actualOrdinaryNegativeAliasEquiv432 step).left_inv j.1⟩
    simp [hn,eq_comm]
  have hc:actualOrdinaryAliasUnit432 step (actualOrdinaryAliasJointNeg432 step j) (.inr ())=
      star (actualOrdinaryAliasUnit432 step j (.inr ())):=by
    rcases j with j|j <;> simp [actualOrdinaryAliasUnit432,actualOrdinaryAliasJointNeg432]
  rw [hu,hc,actualOrdinaryAliasNoiseConj432 step hOdd p hr]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryAliasNoiseSharpReal432
