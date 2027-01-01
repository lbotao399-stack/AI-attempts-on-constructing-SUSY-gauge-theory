import ActualEllContourCompactNonzero432
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Joint actual contour parameter and physical momentum.
The real contour is the literal restriction of a complex circle
parameter; log is used only at the true right-half-plane contour. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
theorem actualContourMatrixDetAnalyticAt432
    {E K:Type}[NormedAddCommGroup E][NormedSpace ℂ E][Fintype K][DecidableEq K]
    (F:E→Matrix K K ℂ)(p:E)
    (hF:AnalyticAt ℂ F p):
    AnalyticAt ℂ (fun q=>(F q).det) p:=by
  simp_rw [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have hP:AnalyticAt ℂ (fun q:E=>∏i:K,F q (σ i) i) p:=by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hF) (σ i))) i
  exact hP.const_smul

theorem actualContourMatrixAdjugateEntryAnalyticAt432
    {E K:Type}[NormedAddCommGroup E][NormedSpace ℂ E][Fintype K][DecidableEq K]
    (F:E→Matrix K K ℂ)(p:E)
    (hF:AnalyticAt ℂ F p)(i j:K):
    AnalyticAt ℂ (fun q=>(F q).adjugate i j) p:=by
  simp_rw [Matrix.adjugate_apply]
  apply actualContourMatrixDetAnalyticAt432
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
theorem actualContourMatrixInvAnalyticAt432
    {E K:Type}[NormedAddCommGroup E][NormedSpace ℂ E][Fintype K][DecidableEq K]
    (F:E→Matrix K K ℂ)(p:E)
    (hF:AnalyticAt ℂ F p)(hd:(F p).det≠0):
    AnalyticAt ℂ (fun q=>(F q)⁻¹) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((actualContourMatrixDetAnalyticAt432 F p hF).inv hd).mul
    (actualContourMatrixAdjugateEntryAnalyticAt432 F p hF i j)


def actualEllComplexContourPoint432 (row:ActualOrdinaryRowConstants)(t:ℂ):ℂ:=
  (((row.fineRoot.lower+row.fineRoot.upper)/2:ℝ):ℂ)+
    ((row.fineRoot.upper/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*t)

theorem actualEllComplexContourPointAnalytic432
    (row:ActualOrdinaryRowConstants)(t:ℂ):
    AnalyticAt ℂ (actualEllComplexContourPoint432 row) t:=by
  unfold actualEllComplexContourPoint432
  exact analyticAt_const.add (analyticAt_const.mul
    ((analyticAt_const.mul analyticAt_id).cexp))

def actualEllComplexContourMatrix432 (steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(pt:HistMomentum × ℂ):Matrix HistTwo HistTwo ℂ:=
  actualEllComplexContourPoint432 row pt.2 • (1:Matrix HistTwo HistTwo ℂ)-
    (actualModifiedH (actualDiagonalHistory steps) row.σfine pt.1-
      (row.cdfine:ℂ) • 1)

theorem actualEllComplexContourMatrixAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℂ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p):
    AnalyticAt ℂ (actualEllComplexContourMatrix432 steps row) (p,t):=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [actualEllComplexContourMatrix432,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hz:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>actualEllComplexContourPoint432 row pt.2) (p,t):=
    AnalyticAt.comp (g:=actualEllComplexContourPoint432 row) (f:=fun pt:HistMomentum × ℂ=>pt.2) (actualEllComplexContourPointAnalytic432 row t) analyticAt_snd
  have hentry:= (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hH) i)) j
  have hE : AnalyticAt ℂ (fun pt:HistMomentum × ℂ => actualModifiedH (actualDiagonalHistory steps) row.σfine pt.1 i j) (p,t):=
    AnalyticAt.comp (g:=fun q=>actualModifiedH (actualDiagonalHistory steps) row.σfine q i j) (f:=fun pt:HistMomentum × ℂ=>pt.1) hentry analyticAt_fst
  exact (hz.mul analyticAt_const).sub (hE.sub analyticAt_const)

theorem actualEllComplexContourInvAnalyticAt432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (p:HistMomentum)(t:ℝ)
    (hH:AnalyticAt ℂ (actualModifiedH (actualDiagonalHistory steps) row.σfine) p)
    (hd:(actualEllContourMatrix432 steps row p t).det≠0):
    AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>(actualEllComplexContourMatrix432 steps row pt)⁻¹)
      (p,(t:ℂ)):=by
  apply actualContourMatrixInvAnalyticAt432
  · exact actualEllComplexContourMatrixAnalyticAt432 steps row p t hH
  · exact hd

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualEllComplexContourInvAnalyticAt432
