import ActualHistoryPoleAnalytic432
import ActualOrdinaryPositiveRowsSymbol432
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Analytic.Constructions

/-! Literal actual modified gauge metric and its positive contour
resolvent are holomorphic at every actual nonsingular point of the
admitted strip. No analytic conjugate at nonreal momentum. The
original contour spectral separation supplies determinant nonzero. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

/-- Finite matrix polynomial determinant, using the same
entrywise analytic topology as the actual current metric. -/
theorem actualHistoryMatrixDetAnalyticAt432
    {K:Type}[Fintype K][DecidableEq K]
    (F:HistMomentum→Matrix K K ℂ)(p:HistMomentum)
    (hF:AnalyticAt ℂ F p):
    AnalyticAt ℂ (fun q=>(F q).det) p:=by
  simp_rw [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have hP:AnalyticAt ℂ (fun q:HistMomentum=>∏i:K,F q (σ i) i) p:=by
    apply Finset.analyticAt_fun_prod
    intro i _
    exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hF) (σ i))) i
  exact hP.const_smul

theorem actualHistoryMatrixAdjugateEntryAnalyticAt432
    {K:Type}[Fintype K][DecidableEq K]
    (F:HistMomentum→Matrix K K ℂ)(p:HistMomentum)
    (hF:AnalyticAt ℂ F p)(i j:K):
    AnalyticAt ℂ (fun q=>(F q).adjugate i j) p:=by
  simp_rw [Matrix.adjugate_apply]
  apply actualHistoryMatrixDetAnalyticAt432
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
theorem actualHistoryMatrixInvAnalyticAt432
    {K:Type}[Fintype K][DecidableEq K]
    (F:HistMomentum→Matrix K K ℂ)(p:HistMomentum)
    (hF:AnalyticAt ℂ F p)(hd:(F p).det≠0):
    AnalyticAt ℂ (fun q=>(F q)⁻¹) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((actualHistoryMatrixDetAnalyticAt432 F p hF).inv hd).mul
    (actualHistoryMatrixAdjugateEntryAnalyticAt432 F p hF i j)

theorem actualHistoryMatrixMulAnalyticAt432
    {K R T:Type}[Fintype R]
    (F:HistMomentum→Matrix K R ℂ)(G:HistMomentum→Matrix R T ℂ)
    [Fintype K][Fintype T]
    (p:HistMomentum)(hf:AnalyticAt ℂ F p)(hg:AnalyticAt ℂ G p):
    AnalyticAt ℂ (fun q=>F q*G q) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hf) i)) k).mul
    ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hg) k)) j)

theorem actualHistDnextAnalyticAt432 (r:ℕ)(p:HistMomentum):
    AnalyticAt ℂ (histDnext r) p:=by
  apply analyticAt_pi_iff.mpr
  intro I
  apply analyticAt_pi_iff.mpr
  intro J
  unfold histDnext
  apply Finset.analyticAt_fun_sum
  intro a _
  by_cases ha:I.val.erase a=J.val
  · simp only [ha,if_true]
    exact analyticAt_const.mul (actualHistQAnalyticAt432 a p)
  · simpa [ha] using (analyticAt_const : AnalyticAt ℂ (fun _:HistMomentum=>(0:ℂ)) p)

theorem actualHistDnextStarAnalyticAt432 (r:ℕ)(p:HistMomentum):
    AnalyticAt ℂ (histDnextStar r) p:=by
  apply analyticAt_pi_iff.mpr
  intro I
  apply analyticAt_pi_iff.mpr
  intro J
  have h:= (actualHistDnextAnalyticAt432 r (-p)).comp
    (analyticAt_id.neg : AnalyticAt ℂ (fun q:HistMomentum=>-q) p)
  exact (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp h) J)) I

/-- Original (8.29) actual analytic modified inverse metric. -/
theorem actualModifiedHistoryHinvAnalyticAt432
    (S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) p)
    (hd:(actualRegularHsymbol S p).det≠0):
    AnalyticAt ℂ (actualModifiedHinv S σ) p:=by
  have hInv:=actualHistoryMatrixInvAnalyticAt432 (actualRegularHsymbol S) p hH hd
  unfold actualModifiedHinv
  have h1:=actualHistoryMatrixMulAnalyticAt432 _ _ p hInv
    (actualHistDnextStarAnalyticAt432 2 p)
  have h2:=actualHistoryMatrixMulAnalyticAt432 _ _ p h1
    (actualHistDnextAnalyticAt432 2 p)
  have h3:=actualHistoryMatrixMulAnalyticAt432 _ _ p h2 hInv
  apply hInv.add
  convert (h3.const_smul (c:=(σ:ℂ))) using 1
  funext q
  rfl

theorem actualModifiedHistoryHAnalyticAt432
    (S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) p)
    (hd:(actualRegularHsymbol S p).det≠0)
    (hmd:(actualModifiedHinv S σ p).det≠0):
    AnalyticAt ℂ (actualModifiedH S σ) p:=
  actualHistoryMatrixInvAnalyticAt432 (actualModifiedHinv S σ) p
    (actualModifiedHistoryHinvAnalyticAt432 S σ p hH hd) hmd

/-- Exact pointwise actual contour matrix resolvent. The true
fixed positive circle gap and smaller-strip Neumann supplier give
the determinant premise for all its t values. -/
theorem actualHistoryEllContourResolventAnalyticAt432
    (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(z:ℂ)(p:HistMomentum)
    (hH:AnalyticAt ℂ (actualRegularHsymbol S) p)
    (hd:(actualRegularHsymbol S p).det≠0)
    (hmd:(actualModifiedHinv S σ p).det≠0)
    (hz:(z • (1:Matrix HistTwo HistTwo ℂ)-
      (actualModifiedH S σ p-(cd:ℂ) • 1)).det≠0):
    AnalyticAt ℂ (fun q=>(z • (1:Matrix HistTwo HistTwo ℂ)-
      (actualModifiedH S σ q-(cd:ℂ) • 1))⁻¹) p:=by
  apply actualHistoryMatrixInvAnalyticAt432 _ _ _ hz
  exact analyticAt_const.sub ((actualModifiedHistoryHAnalyticAt432 S σ p hH hd hmd).sub
    analyticAt_const)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualModifiedHistoryHAnalyticAt432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryEllContourResolventAnalyticAt432
