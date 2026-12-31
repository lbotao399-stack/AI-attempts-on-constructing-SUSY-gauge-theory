import ActualHistoryIntegerMomentumPeriod432
import ActualOrdinaryNegativeAliasCore432
import ActualOrdinaryBareHistoryPole432

/-! Actual ordinary reality precursor: even normalized regular
diagonal H. No claim of unrestricted periodicity of individual
principal factors. Odd alias reflection is an exact permutation;
hard2 asymmetric aliases keep their true periodic wraps. -/
noncomputable section
set_option maxHeartbeats 2500000
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

structure ActualHistoryEvenSplit432 (S:ActualDiagonalPoleSplit):Prop where
  s:∀p,S.s (-p)=S.s p
  a:∀p i,S.a (-p) i=S.a p i
  rem:∀p i,S.rem (-p) i=S.rem p i

theorem actualHistScaleNeg432 (L:ℕ)(p:HistMomentum):
    histScale L (-p)=-histScale L p:=by funext i; simp [histScale,neg_div]

theorem actualHistDeltaEven432 (p:HistMomentum):histDelta (-p)=histDelta p:=by
  unfold histDelta histQstar
  simp only [neg_neg]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualHistoryEvenGmer432 (S:ActualDiagonalPoleSplit)(h:ActualHistoryEvenSplit432 S)
    (p:HistMomentum)(i:Fin 4):S.Gmer (-p) i=S.Gmer p i:=by
  simp [ActualDiagonalPoleSplit.Gmer,ActualDiagonalPoleSplit.Ghat,h.s,h.a,h.rem]

theorem actualHardTwoAliasNegWrap432 (p:HistMomentum)(l:HistAlias 2):
    histAliasMomentum 2 (-p) l=
      actualHistoryMomentumTranslate432 (-(histAliasMomentum 2 p l)) (fun i=>((l i).val:ℤ)):=by
  funext i
  simp [histAliasMomentum,actualHistoryMomentumTranslate432]
  ring

theorem actualHardTwoEvenSplit432:ActualHistoryEvenSplit432 actualHardTwoPoleSplit:=by
  constructor
  · intro p
    simp [actualHardTwoPoleSplit,actualHistScaleNeg432,actualHistDeltaEven432]
  · intro p i
    simp [actualHardTwoPoleSplit,actualHistScaleNeg432] <;> ring
  · intro p i
    change (∑l∈Finset.univ.erase (histPrincipalAlias 2 (by decide)),
      let k:=histAliasMomentum 2 (-p) l; histLine 2 k i*histLine 2 (-k) i/histDelta k)/16=
      (∑l∈Finset.univ.erase (histPrincipalAlias 2 (by decide)),
      let k:=histAliasMomentum 2 p l; histLine 2 k i*histLine 2 (-k) i/histDelta k)/16
    apply congrArg (fun z:ℂ=>z/16)
    apply Finset.sum_congr rfl
    intro l _
    dsimp only
    rw [actualHardTwoAliasNegWrap432,actualHistoryNegTranslate432,
      actualHistLinePeriod432,actualHistLinePeriod432,actualHistDeltaPeriod432,
      actualHistDeltaEven432,neg_neg]
    ring

theorem actualOrdinaryBareEvenSplit432:ActualHistoryEvenSplit432 actualOrdinaryBarePoleSplit432:=by
  constructor
  · exact actualHistDeltaEven432
  · intro p i; rfl
  · intro p i; rfl

def actualOrdinaryNegativeAliasEquiv432 (step:ActualOrdinaryHistoryStep):Equiv.Perm (HistAlias step.L) where
  toFun:=actualOrdinaryNegativeAlias step
  invFun:=actualOrdinaryNegativeAlias step
  left_inv:=by
    intro l; funext i; apply Fin.ext
    unfold actualOrdinaryNegativeAlias
    simp only
    have h:=(l i).isLt
    omega
  right_inv:=by
    intro l; funext i; apply Fin.ext
    unfold actualOrdinaryNegativeAlias
    simp only
    have h:=(l i).isLt
    omega

theorem actualOrdinaryNegativeAliasPrincipal432 (step:ActualOrdinaryHistoryStep)
    (hodd:step.L%2=1):
    actualOrdinaryNegativeAlias step (histPrincipalAlias step.L step.hL)=
      histPrincipalAlias step.L step.hL:=by
  funext i
  apply Fin.ext
  simp [actualOrdinaryNegativeAlias,histPrincipalAlias]
  omega

theorem actualOrdinaryEvenSplitStep432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualHistoryEvenSplit432 S)(hodd:step.L%2=1):
    ActualHistoryEvenSplit432 (actualOrdinaryPoleStep S step):=by
  constructor
  · intro p; simp [actualOrdinaryPoleStep,actualHistScaleNeg432,h.s]
  · intro p i
    simp [actualOrdinaryPoleStep,actualHistScaleNeg432,h.a,histFilterStar] <;> ring
  · intro p i
    classical
    let l0:=histPrincipalAlias step.L step.hL
    let E:=actualOrdinaryNegativeAliasEquiv432 step
    let F:=fun (p:HistMomentum)(l:HistAlias step.L)=>
      let k:=histAliasMomentum step.L p l
      histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i
    have hp:E l0=l0:=actualOrdinaryNegativeAliasPrincipal432 step hodd
    have hF:∀l,F (-p) (E l)=F p l:=by
      intro l
      change F (-p) (actualOrdinaryNegativeAlias step l)=F p l
      unfold F
      rw [actualOrdinaryNegativeAliasMomentum step hodd p l]
      dsimp only
      rw [actualHistoryEvenGmer432 S h]
      simp only [histFilterStar,neg_neg]; ring
    have hFull:(∑l:HistAlias step.L,F (-p) l)=∑l:HistAlias step.L,F p l:=by
      rw [←Equiv.sum_comp E (F (-p))]
      exact Finset.sum_congr rfl (fun l _=>hF l)
    have hZero:F (-p) l0=F p l0:=by simpa only [hp] using hF l0
    have hTail:(∑l∈Finset.univ.erase l0,F (-p) l)=∑l∈Finset.univ.erase l0,F p l:=by
      have h1:=Finset.sum_erase_add (s:=Finset.univ) (f:=F (-p)) (Finset.mem_univ l0)
      have h2:=Finset.sum_erase_add (s:=Finset.univ) (f:=F p) (Finset.mem_univ l0)
      rw [hFull] at h1
      rw [hZero] at h1
      exact add_right_cancel (h1.trans h2.symm)
    unfold actualOrdinaryPoleStep
    change
      (histFilter step.L step.J (histScale step.L (-p)) i*
        histFilterStar step.L step.J (histScale step.L (-p)) i*S.rem (histScale step.L (-p)) i+
        ∑l∈Finset.univ.erase l0,F (-p) l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹=
      (histFilter step.L step.J (histScale step.L p) i*
        histFilterStar step.L step.J (histScale step.L p) i*S.rem (histScale step.L p) i+
        ∑l∈Finset.univ.erase l0,F p l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹
    rw [hTail,actualHistScaleNeg432,h.rem]
    simp only [histFilterStar,neg_neg]; ring

theorem actualHistoryEvenSplitFold432 (S:ActualDiagonalPoleSplit)(steps:List ActualOrdinaryHistoryStep)
    (hS:ActualHistoryEvenSplit432 S)(hL:∀s∈steps,s.L%2=1):
    ActualHistoryEvenSplit432 (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact hS
  | cons step steps ih=>
    exact ih _ (actualOrdinaryEvenSplitStep432 S step hS (hL step (by simp)))
      (fun s hs=>hL s (by simp [hs]))

theorem actualHistoryEvenRegularH432 (S:ActualDiagonalPoleSplit)(h:ActualHistoryEvenSplit432 S)
    (p:HistMomentum):actualRegularHsymbol S (-p)=actualRegularHsymbol S p:=by
  have hH:actualRegularHscalar S (-p)=actualRegularHscalar S p:=by
    unfold actualRegularHscalar
    simp only [neg_neg,ActualDiagonalPoleSplit.Ghat,h.s,h.a,h.rem,histQstar]
    rw [mul_comm (S.b (-p)) (S.b p)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold actualRegularHsymbol actualRegularHentry
  simp only [hH,ActualDiagonalPoleSplit.Ghat,h.s,h.a,h.rem]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryEvenRegularH432

#print axioms Step17Source.Occupied.HardTwo.actualHardTwoEvenSplit432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryEvenSplitStep432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryEvenSplitFold432
