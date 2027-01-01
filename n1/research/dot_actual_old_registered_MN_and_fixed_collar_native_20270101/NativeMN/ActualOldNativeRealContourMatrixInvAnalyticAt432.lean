import ActualEllContourJointAnalytic432

/-! Actual adjugate and determinant joint real analyticity,
using complex entries but only genuine real parameter differentiation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
theorem actualOldNativeRealContourMatrixDetAnalyticAt432
    {E K:Type}[NormedAddCommGroup E][NormedSpace ℝ E][Fintype K][DecidableEq K]
    (F:E→Matrix K K ℂ)(p:E)
    (hF:AnalyticAt ℝ F p):
    AnalyticAt ℝ (fun q=>(F q).det) p:=by
  simp_rw [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have hP:AnalyticAt ℝ (fun q:E=>∏i:K,F q (σ i) i) p:=by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hF) (σ i))) i
  exact hP.const_smul

theorem actualOldNativeRealContourMatrixAdjugateEntryAnalyticAt432
    {E K:Type}[NormedAddCommGroup E][NormedSpace ℝ E][Fintype K][DecidableEq K]
    (F:E→Matrix K K ℂ)(p:E)
    (hF:AnalyticAt ℝ F p)(i j:K):
    AnalyticAt ℝ (fun q=>(F q).adjugate i j) p:=by
  simp_rw [Matrix.adjugate_apply]
  apply actualOldNativeRealContourMatrixDetAnalyticAt432
  apply analyticAt_pi_iff.mpr
  intro a
  apply analyticAt_pi_iff.mpr
  intro b
  by_cases haj:a=j
  · simp only [Matrix.updateRow_apply,haj,if_true]
    exact analyticAt_const
  · simpa [Matrix.updateRow_apply,haj] using
      ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hF) a)) b)

/-- Matrix inverse using actual finite determinant and adjugate
polynomials, avoiding a conflicting choice of matrix norm. -/
theorem actualOldNativeRealContourMatrixInvAnalyticAt432
    {E K:Type}[NormedAddCommGroup E][NormedSpace ℝ E][Fintype K][DecidableEq K]
    (F:E→Matrix K K ℂ)(p:E)
    (hF:AnalyticAt ℝ F p)(hd:(F p).det≠0):
    AnalyticAt ℝ (fun q=>(F q)⁻¹) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((actualOldNativeRealContourMatrixDetAnalyticAt432 F p hF).inv hd).mul
    (actualOldNativeRealContourMatrixAdjugateEntryAnalyticAt432 F p hF i j)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRealContourMatrixInvAnalyticAt432
