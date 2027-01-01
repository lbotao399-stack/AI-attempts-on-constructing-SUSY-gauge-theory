import ActualHistoryCumulativePrincipal432
import ActualHistoryCumulativeAliasDigit432

/-! One exact cumulative covariance pull of actual ordinary
filters; no positivity or principal evaluation assumed for G.
Use later with actual hard base Gmer and true noise endpoints.
All aliases and physical L^-4 factors retained. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistCumulativeFilter432 (C:ActualHistCumulative432)(k:HistMomentum)(i:Fin 4):ℂ:=
  C.box k*histLine C.width k i

def actualHistCumulativePull432 (C:ActualHistCumulative432)
    (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):ℂ:=
  (∑l:HistAlias C.width,
    let k:=histAliasMomentum C.width p l
    actualHistCumulativeFilter432 C k i*
      actualHistCumulativeFilter432 C (-k) i*G k i)/(C.width:ℂ)^4

def actualHistOrdinaryPull432 (s:ActualOrdinaryHistoryStep)
    (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):ℂ:=
  (∑l:HistAlias s.L,
    let k:=histAliasMomentum s.L p l
    histFilter s.L s.J k i*histFilterStar s.L s.J k i*G k i)/(s.L:ℂ)^4

theorem actualHistAppendFilter432 (C:ActualHistCumulative432)(s:ActualOrdinaryHistoryStep)
    (k:HistMomentum)(i:Fin 4):
    actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) k i=
      actualHistCumulativeFilter432 C k i*histFilter s.L s.J (actualHistScaleUp432 C.width k) i:=by
  simp only [actualHistCumulativeFilter432,actualHistAppendCumulative432,histFilter,
    actualHistLineMul432]
  ring

theorem actualHistScaleUpNeg432 (A:ℕ)(p:HistMomentum):
    actualHistScaleUp432 A (-p)= -actualHistScaleUp432 A p:=by
  funext i
  simp [actualHistScaleUp432]

def actualHistAliasAppendEquiv432 (A B:ℕ):
    HistAlias B×HistAlias A≃HistAlias (B*A):=
  (Equiv.prodComm _ _).trans ((actualHistAliasDigitEquiv432 A B).trans
    (Equiv.piCongrRight (fun _=>finCongr (Nat.mul_comm A B))))

theorem actualHistAliasAppendMomentum432 (A B:ℕ)(hA:A%2=1)(hB:B%2=1)
    (p:HistMomentum)(a:HistAlias A)(b:HistAlias B):
    histAliasMomentum (B*A) p (actualHistAliasAppendEquiv432 A B (b,a))=
      histAliasMomentum A (histAliasMomentum B p b) a:=by
  rw [actualHistAliasNestedMomentum432 A B hA hB]
  funext i
  simp [actualHistAliasAppendEquiv432,histAliasMomentum,Nat.mul_comm]

/-- Summand equality with the physical lifted outer filter,
including its reverse-momentum analytic factor. -/
theorem actualHistAppendPullSummand432 (C:ActualHistCumulative432)
    (s:ActualOrdinaryHistoryStep)(hC:C.width%2=1)(hs:s.L%2=1)
    (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4)
    (b:HistAlias s.L)(a:HistAlias C.width):
    let q:=histAliasMomentum s.L p b
    let k:=histAliasMomentum C.width q a
    let k':=histAliasMomentum (actualHistAppendCumulative432 C s).width p
      (actualHistAliasAppendEquiv432 C.width s.L (b,a))
    actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) k' i*
      actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) (-k') i*G k' i=
      histFilter s.L s.J q i*histFilterStar s.L s.J q i*
      (actualHistCumulativeFilter432 C k i*actualHistCumulativeFilter432 C (-k) i*G k i):=by
  let k' := histAliasMomentum (s.L*C.width) p
      (actualHistAliasAppendEquiv432 C.width s.L (b,a))
  change actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) k' i*
      actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) (-k') i*G k' i = _
  have hk : k' = histAliasMomentum C.width (histAliasMomentum s.L p b) a :=
    actualHistAliasAppendMomentum432 C.width s.L hC hs p a b
  rw [hk, 
    actualHistAppendFilter432,actualHistAppendFilter432,actualHistScaleUpNeg432]
  rw [actualHistNestedOuterFilter432 C.width s.L s.J (by omega),
    ←show histFilterStar s.L s.J (actualHistScaleUp432 C.width
      (histAliasMomentum C.width (histAliasMomentum s.L p b) a)) i=
      histFilter s.L s.J (-actualHistScaleUp432 C.width
        (histAliasMomentum C.width (histAliasMomentum s.L p b) a)) i from rfl,
    actualHistNestedOuterFilterStar432 C.width s.L s.J (by omega)]
  ring

/-- Exact one chronological suffix extension, with all nested
aliases reindexed once. -/
theorem actualHistCumulativePullAppend432 (C:ActualHistCumulative432)
    (s:ActualOrdinaryHistoryStep)(hC:C.width%2=1)(hs:s.L%2=1)
    (G:HistMomentum→Fin 4→ℂ)(p:HistMomentum)(i:Fin 4):
    actualHistCumulativePull432 (actualHistAppendCumulative432 C s) G p i=
      actualHistOrdinaryPull432 s (actualHistCumulativePull432 C G) p i:=by
  have hCn:(C.width:ℂ)≠0:=by exact_mod_cast (show C.width≠0 by omega)
  have hLn:(s.L:ℂ)≠0:=by exact_mod_cast s.hL.ne'
  unfold actualHistCumulativePull432 actualHistOrdinaryPull432
  have hsum:
      (∑l:HistAlias (s.L*C.width),
        let k:=histAliasMomentum (s.L*C.width) p l
        actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) k i*
          actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) (-k) i*G k i)=
      ∑b:HistAlias s.L,∑a:HistAlias C.width,
        let q:=histAliasMomentum s.L p b
        let k:=histAliasMomentum C.width q a
        histFilter s.L s.J q i*histFilterStar s.L s.J q i*
          (actualHistCumulativeFilter432 C k i*actualHistCumulativeFilter432 C (-k) i*G k i):=by
    rw [←(actualHistAliasAppendEquiv432 C.width s.L).sum_comp _,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    exact actualHistAppendPullSummand432 C s hC hs G p i b a
  -- Preserve exactly the once-per-suffix normalization.
  change (∑l:HistAlias (s.L*C.width),
        let k:=histAliasMomentum (s.L*C.width) p l
        actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) k i*
          actualHistCumulativeFilter432 (actualHistAppendCumulative432 C s) (-k) i*G k i)
        / ((s.L*C.width:ℕ):ℂ)^4 = _
  rw [hsum,Nat.cast_mul,mul_pow,mul_comm ((s.L:ℂ)^4) ((C.width:ℂ)^4),←div_div]
  rw [Finset.sum_div]
  apply congrArg (fun z:ℂ=>z/(s.L:ℂ)^4)
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.mul_sum]
  ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCumulativePullAppend432
