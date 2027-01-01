import ActualOldBareAliasDenominatorCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set
/-- Previous actual history evaluated on a nonprincipal next
ordinary alias is safe on the whole complex numerical cube. -/
theorem actualOldCumulativeNextNonprincipalSafe432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (s:ActualOrdinaryHistoryStep)(hs:s.L%2=1)(p:HistMomentum)
    (hp:ActualHistoryNumericalCube432 p)
    (l:HistAlias s.L)(hl:l≠histPrincipalAlias s.L s.hL):
    (actualOldDiagonalHistory432 steps).s (histAliasMomentum s.L p l)≠0:=by
  let C:=actualHistCumulative432 steps
  let A:=C.width
  have hA:A%2=1:=actualHistCumulativeWidthOdd432 steps hL
  have hAp:0<A:=by omega
  have hC:=actualOrdinaryBareCumulativePrincipal432 steps
  let a:=histPrincipalAlias A hAp
  let d:=actualHistAliasDigitEquiv432 A s.L (a,l)
  have hAP:(A*s.L)%2=1:=by simp [Nat.mul_mod,hA,hs]
  have hd:d≠histPrincipalAlias (A*s.L) (by omega) :=by
    intro h
    exact hl ((actualHistAliasDigitPrincipal432 A s.L hA hs a l).mp h).2
  have hK:histScale A (histAliasMomentum s.L p l)=histAliasMomentum (A*s.L) p d:=by
    rw [←histAliasPrincipalMomentum A hAp]
    exact actualHistAliasNestedMomentum432 A s.L hA hs p a l
  have hn:=actualOldBareNonprincipalDenominator432 (A*s.L) hAP p d hd
    (actualHistoryNumericalCubeWide432 p hp) (fun i=>(hp i).2)
  have hD:0≤actualHistAliasSquare432 (A*s.L) d:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hW:0<A*s.L:=Nat.mul_pos hAp s.hL
  have hr:0<((A*s.L:ℕ):ℝ):=by exact_mod_cast hW
  have hPos:0<‖actualOldBarePoleSplit432.s (histAliasMomentum (A*s.L) p d)‖:=
    (show 0<(1+actualHistAliasSquare432 (A*s.L) d)/(72*((A*s.L:ℕ):ℝ)^2) by positivity).trans_le hn
  rw [actualOldHistorySourceEqual432,hC.s]
  change (A:ℂ)^2*actualOldBarePoleSplit432.s (histScale A (histAliasMomentum s.L p l))≠0
  rw [hK]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hAp.ne')) (norm_pos_iff.mp hPos)

/-- Actual literal recursively stored pole split holomorphic
on one fixed numerical cube for *every* admitted history. -/
theorem actualOldHistoryUniformPoleAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ActualHistoryPoleAnalyticAt432 (actualOldDiagonalHistory432 steps) p:=by
  induction steps using List.reverseRecOn generalizing p with
  | nil=>
    constructor
    · exact actualHistDeltaAnalyticAt432 p
    · exact analyticAt_const
    · intro i; exact analyticAt_const
    · intro i; exact analyticAt_const
  | append_singleton ss s ih=>
    have hs:=hL s (by simp)
    have hss:∀t∈ss,t.L%2=1:=fun t ht=>hL t (by simp [ht])
    unfold actualOldDiagonalHistory432
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    apply actualOrdinaryPoleStepAnalyticAt432
    · exact ih hss _ (actualHistScaleNumericalCube432 s.L hs p hp)
    · intro l _
      exact ih hss _ (actualHistAliasNumericalCube432 s.L hs p hp l)
    · intro l hl
      exact actualOldCumulativeNextNonprincipalSafe432 ss hss s hs p hp l
        (Finset.mem_erase.mp hl).1


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistoryUniformPoleAnalytic432
