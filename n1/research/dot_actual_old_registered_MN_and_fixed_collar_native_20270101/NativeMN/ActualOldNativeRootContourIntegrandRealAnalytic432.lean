import ActualOldNativeRootContourUniformSafe432
import ActualOldNativeRealContourMatrixInvAnalyticAt432
import ActualEllContourIntegralDerivative432

/-! The prescribed circular root integrand is jointly real analytic,
and its momentum slices are complex differentiable at the same actual
nonzero determinant. This suffices for the actual compact integral. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set MeasureTheory

theorem actualOldNativeMatrixInvDifferentiableAt432 {I:Type}[Fintype I][DecidableEq I]
    (A:HistMomentum→Matrix I I ℂ)(p:HistMomentum)
    (hA:∀i j,DifferentiableAt ℂ (fun q=>A q i j) p)(hd:(A p).det≠0)(i j:I):
    DifferentiableAt ℂ (fun q=>(A q)⁻¹ i j) p:=by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply DifferentiableAt.mul ((actualOldNativeMatrixDetDifferentiableAt432 A p hA).inv hd)
  simp_rw [Matrix.adjugate_apply]
  apply actualOldNativeMatrixDetDifferentiableAt432
  intro a b
  by_cases haj:a=j
  · simp only [Matrix.updateRow_apply,haj,if_true]
    fun_prop
  · simpa [Matrix.updateRow_apply,haj] using hA a b

def actualOldNativeComplexRootContourPoint432(m M:ℝ)(t:ℂ):ℂ:=
  (((m+M)/2:ℝ):ℂ)+((M/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*t)

def actualOldNativeRootContourIntegrand432 {I:Type}[Fintype I][DecidableEq I]
    (B:HistMomentum→Matrix I I ℂ)(m M:ℝ)(i j:I)(pt:HistMomentum × ℂ):ℂ:=
  let z:=actualOldNativeComplexRootContourPoint432 m M pt.2
  Complex.exp (Complex.log z/2)*((z • (1:Matrix I I ℂ)-B pt.1)⁻¹ i j)*
    ((M/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2)

theorem actualOldNativeComplexRootContourPointAnalytic432(m M:ℝ)(t:ℂ):
    AnalyticAt ℂ (actualOldNativeComplexRootContourPoint432 m M) t:=by
  unfold actualOldNativeComplexRootContourPoint432
  exact analyticAt_const.add (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp))

theorem actualOldNativeRootContourIntegrandRealAnalytic432
    {I:Type}[Fintype I][DecidableEq I](B:HistMomentum→Matrix I I ℂ)(m M:ℝ)
    (hm:0<m)(hmM:m≤M)(i j:I)(p:HistMomentum)(t:ℝ)
    (hB:∀a b,AnalyticAt ℝ (fun q=>B q a b) p)
    (hd:(actualOldNativeRootContourMatrix432 B m M p t).det≠0):
    AnalyticAt ℝ (actualOldNativeRootContourIntegrand432 B m M i j) (p,(t:ℂ)):=by
  let z:=actualOldNativeComplexRootContourPoint432 m M
  let A:HistMomentum × ℂ→Matrix I I ℂ:=fun pt=>z pt.2 • (1:Matrix I I ℂ)-B pt.1
  have hz:AnalyticAt ℂ (fun pt:HistMomentum × ℂ=>z pt.2) (p,(t:ℂ)):=
    AnalyticAt.comp (g:=z) (f:=fun pt:HistMomentum × ℂ=>pt.2)
      (actualOldNativeComplexRootContourPointAnalytic432 m M t) analyticAt_snd
  have hsl:z (t:ℂ)∈Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inl (actualOldNativeRootContourPointBounds432 m M t hm hmM).1
  have hs:AnalyticAt ℝ (fun pt:HistMomentum × ℂ=>Complex.exp (Complex.log (z pt.2)/2)) (p,(t:ℂ)):=
    (((hz.clog hsl).div_const (c:=2)).cexp).restrictScalars
  have hAm:AnalyticAt ℝ A (p,(t:ℂ)):=by
    apply analyticAt_pi_iff.mpr;intro a
    apply analyticAt_pi_iff.mpr;intro b
    change AnalyticAt ℝ (fun pt:HistMomentum × ℂ=>(z pt.2 • (1:Matrix I I ℂ)-B pt.1) a b) _
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact ((hz.restrictScalars).mul analyticAt_const).sub
      (AnalyticAt.comp (g:=fun q=>B q a b) (f:=fun pt:HistMomentum × ℂ=>pt.1) (hB a b) analyticAt_fst)
  have hR:=actualOldNativeRealContourMatrixInvAnalyticAt432 A (p,(t:ℂ)) hAm hd
  have hRab:= (analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp hR) i)) j
  have hp:AnalyticAt ℝ (fun pt:HistMomentum × ℂ=>Complex.exp ((2*Real.pi:ℂ)*Complex.I*pt.2)) (p,(t:ℂ)):=
    ((analyticAt_const.mul analyticAt_snd).cexp : AnalyticAt ℂ _ _).restrictScalars
  exact ((hs.mul hRab).mul analyticAt_const).mul hp

theorem actualOldNativeRootContourIntegrandDifferentiable432
    {I:Type}[Fintype I][DecidableEq I](B:HistMomentum→Matrix I I ℂ)(m M:ℝ)
    (i j:I)(p:HistMomentum)(t:ℝ)
    (hB:∀a b,DifferentiableAt ℂ (fun q=>B q a b) p)
    (hd:(actualOldNativeRootContourMatrix432 B m M p t).det≠0):
    DifferentiableAt ℂ (fun q=>actualOldNativeRootContourIntegrand432 B m M i j (q,(t:ℂ))) p:=by
  let A:=fun q=>actualOldNativeRootContourMatrix432 B m M q t
  have hA:∀a b,DifferentiableAt ℂ (fun q=>A q a b) p:=by
    intro a b
    unfold A actualOldNativeRootContourMatrix432
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    exact DifferentiableAt.sub (by fun_prop) (hB a b)
  have h:=actualOldNativeMatrixInvDifferentiableAt432 A p hA hd i j
  unfold actualOldNativeRootContourIntegrand432
  dsimp
  exact ((DifferentiableAt.mul (by fun_prop) h).mul (by fun_prop)).mul (by fun_prop)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootContourIntegrandRealAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeRootContourIntegrandDifferentiable432
