import ActualOldEllRealityJDual432
import ActualOrdinaryA0MeromorphicReality432

/-! Actual corrected dual scalar factors on real momenta.
No periodicity for principal pole factors is inferred. The actual
odd negative-alias reindex stays on the same real cube. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder

theorem actualOldGhatReverseConj432(S:ActualDiagonalPoleSplit)
    (hEven:ActualHistoryEvenSplit432 S)(p:HistMomentum)
    (hPos:ActualHistoryRealPositiveSplit432 S p)(i:Fin 4):
    S.Ghat (-p) i=star (S.Ghat p i):=by
  obtain ⟨x,hx,he⟩:=actualHistoryGhatPositive432 S p hPos i
  rw [show S.Ghat (-p) i=S.Ghat p i by simp [ActualDiagonalPoleSplit.Ghat,hEven.s,hEven.a,hEven.rem],he]
  simp

theorem actualOldGmerReverseConj432(S:ActualDiagonalPoleSplit)
    (hEven:ActualHistoryEvenSplit432 S)(p:HistMomentum)
    (hPos:ActualHistoryRealPositiveSplit432 S p)(hs:S.s p≠0)(i:Fin 4):
    S.Gmer (-p) i=star (S.Gmer p i):=by
  obtain ⟨x,hx,he⟩:=actualHistoryGmerPositive432 S p hPos hs i
  rw [actualHistoryEvenGmer432 S hEven,he]
  simp

theorem actualOldOneStepNumeratorReality432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (hEven:ActualHistoryEvenSplit432 S)(hPos:ActualHistoryPositiveSplitRealCube432 S)(i:Fin 4):
    histOneStepNumerator S step (-p) i=star (histOneStepNumerator S step p i):=by
  let k:=histScale step.L p
  have hk:=actualHistoryRealCubeScale432 step.L step.hL p hp
  have hf:=actualHistFilterConj432 step.L step.J k (fun i=>(hk i).1) i
  have hfn:∀i,((-k) i).im=0:=by intro j; rw [Pi.neg_apply,Complex.neg_im,show (k j).im=0 from (hk j).1,neg_zero]
  have hFneg:=actualHistFilterConj432 step.L step.J (-k) hfn i
  have hg:=actualOldGhatReverseConj432 S hEven k (hPos k hk) i
  unfold histOneStepNumerator
  rw [actualHistScaleNeg432]
  change histFilter step.L step.J (-k) i*histFilterStar step.L step.J (-k) i*S.Ghat (-k) i/(step.L:ℂ)^2=_
  rw [star_div₀,star_mul',star_mul',←hg,←hf]
  simp only [histFilterStar,neg_neg,star_natCast,star_pow]
  simpa [histFilterStar,neg_neg] using congrArg
    (fun z:ℂ=>histFilter step.L step.J (-k) i*z*S.Ghat (-k) i/(step.L:ℂ)^2) hFneg

theorem actualOldOneStepRemainderReality432(S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p)(hEven:ActualHistoryEvenSplit432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hSafe:∀l:HistAlias step.L,l≠histPrincipalAlias step.L step.hL→
      S.s (histAliasMomentum step.L p l)≠0)(i:Fin 4):
    histOneStepRemainder S step (-p) i=star (histOneStepRemainder S step p i):=by
  classical
  let l0:=histPrincipalAlias step.L step.hL
  let E:=actualOrdinaryNegativeAliasEquiv432 step
  let F:=fun (p:HistMomentum)(l:HistAlias step.L)=>
      let k:=histAliasMomentum step.L p l
      histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i
  have hp0:E l0=l0:=actualOrdinaryNegativeAliasPrincipal432 step hodd
  have hF:∀l∈Finset.univ.erase l0,F (-p) (E l)=star (F p l):=by
    intro l hl
    let k:=histAliasMomentum step.L p l
    have hk:=actualHistoryAliasRealCube432 step.L step.hL p hp l
    have hf:=actualHistFilterConj432 step.L step.J k (fun i=>(hk i).1) i
    have hfn:∀i,((-k) i).im=0:=by intro j; rw [Pi.neg_apply,Complex.neg_im,show (k j).im=0 from (hk j).1,neg_zero]
    have hFneg:=actualHistFilterConj432 step.L step.J (-k) hfn i
    have hg:=actualOldGmerReverseConj432 S hEven k (hPos k hk) (hSafe l (Finset.mem_erase.mp hl).1) i
    unfold F
    change _=star (histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i)
    rw [show histAliasMomentum step.L (-p) (E l)=-k from actualOrdinaryNegativeAliasMomentum step hodd p l]
    rw [star_mul',star_mul',←hg,←hf]
    simp only [histFilterStar,neg_neg]
    simpa [histFilterStar,neg_neg] using congrArg
      (fun z:ℂ=>histFilter step.L step.J (-k) i*z*S.Gmer (-k) i) hFneg
  have he:Finset.map E.toEmbedding (Finset.univ.erase l0)=Finset.univ.erase l0:=by
    ext l
    simp [hp0]
  have hSum:(∑l∈Finset.univ.erase l0,F (-p) l)=∑l∈Finset.univ.erase l0,star (F p l):=by
    conv_lhs => rw [←he,Finset.sum_map]
    exact Finset.sum_congr rfl hF
  change (∑l∈Finset.univ.erase l0,F (-p) l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹=
    star ((∑l∈Finset.univ.erase l0,F p l)/(step.L:ℂ)^4+(step.κ:ℂ)⁻¹)
  rw [hSum,star_add,star_div₀,star_sum,star_pow,star_natCast,star_inv₀]
  rw [show star (step.κ:ℂ)=(step.κ:ℂ) by exact Complex.conj_ofReal _]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOneStepNumeratorReality432
#print axioms Step17Source.Occupied.HardTwo.actualOldOneStepRemainderReality432
