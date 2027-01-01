import ActualHistoryUniformPoleAnalytic432
import ActualHistoryNormalizedAliasDenominator432

/-! Actual ordinary-only initial bare Wilson split on the same
pre-width numerical complex box.  All true recursive nonprincipal
poles are screened with W=Pprior rather than 2Pprior.  The
principal pole is never divided in the stored regular functions. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

theorem actualOrdinaryBarePoleAnalyticAt432 (p:HistMomentum):
    ActualHistoryPoleAnalyticAt432 actualOrdinaryBarePoleSplit432 p:=by
  constructor
  · exact actualHistDeltaAnalyticAt432 p
  · exact analyticAt_const
  · intro i; exact analyticAt_const
  · intro i; exact analyticAt_const

theorem actualOrdinaryBareHistoryUniformPoleAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,s.L%2=1)
    (p:HistMomentum)(hp:ActualHistoryNumericalCube432 p):
    ActualHistoryPoleAnalyticAt432 (actualOrdinaryBareDiagonalHistory432 steps) p:=by
  induction steps using List.reverseRecOn generalizing p with
  | nil=>exact actualOrdinaryBarePoleAnalyticAt432 p
  | append_singleton ss s ih=>
    have hs:=hL s (by simp)
    have hss:∀t∈ss,t.L%2=1:=fun t ht=>hL t (by simp [ht])
    unfold actualOrdinaryBareDiagonalHistory432
    rw [List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil]
    apply actualOrdinaryPoleStepAnalyticAt432
    · exact ih hss _ (actualHistScaleNumericalCube432 s.L hs p hp)
    · intro l _
      exact ih hss _ (actualHistAliasNumericalCube432 s.L hs p hp l)
    · intro l hl
      have hBound:=actualOrdinaryBareHistoryOneStepAliasDenominator432 ss s.L hs p l
        (Finset.mem_erase.mp hl).1 (actualHistoryNumericalCubeWide432 p hp) (fun i=>(hp i).2)
      have hSq:0≤actualHistAliasSquare432 s.L l:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
      have hLP:0<(s.L:ℝ):=by exact_mod_cast (show 0<s.L by omega)
      exact norm_pos_iff.mp ((by positivity : 0<
        (1+actualHistAliasSquare432 s.L l)/(288*(s.L:ℝ)^2)).trans_le hBound)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareHistoryUniformPoleAnalytic432
