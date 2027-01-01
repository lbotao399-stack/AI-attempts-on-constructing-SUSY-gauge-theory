import ActualOldNativeOuterChartRho432
/-! Correct smooth (C∞, not analytic) vector outer chart cutoff for
the exact same original compact χ. In ℕ∞ω, top is analytic; this
receiver retains the prior exact rho definition and works on C∞ χ. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators ContDiff
noncomputable section
theorem actualOldNativeOuterChartRhoVectorCInfty432(χ:ℝ→ℝ)(a:ℝ)(ha:0<a)
    (hχ:ContDiff ℝ ∞ χ):
    ContDiff ℝ ∞ (fun v:Fin 3→ℝ=>actualOldNativeOuterChartRho432 χ a (Real.sqrt (∑c:Fin 3,(v c)^2))) :=by
  have he:(fun v:Fin 3→ℝ=>actualOldNativeOuterChartRho432 χ a (Real.sqrt (∑c:Fin 3,(v c)^2)))=
      fun v:Fin 3→ℝ=>χ ((∑c:Fin 3,(v c)^2)/(2*a)^2):=by
    funext v
    unfold actualOldNativeOuterChartRho432
    rw [div_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  rw [he]
  apply hχ.comp
  apply ContDiff.div_const
  apply ContDiff.sum
  intro i _
  exact ((ContinuousLinearMap.proj (R:=ℝ) i : (Fin 3→ℝ)→L[ℝ]ℝ).contDiff).pow 2
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOuterChartRhoVectorCInfty432
