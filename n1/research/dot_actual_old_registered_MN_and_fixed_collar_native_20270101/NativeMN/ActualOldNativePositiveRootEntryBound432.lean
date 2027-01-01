import ActualOldNativeRootContourIntegrandRealAnalytic432

/-! Original positive contour root pointwise absolute bound and
local seam; literal interval length is one, no extra 2π factor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set MeasureTheory

theorem actualOldNativeRootContourSqrtBound432(m M t:ℝ)(hm:0<m)(hmM:m≤M):
    ‖Complex.exp (Complex.log (actualOldNativeRootContourPoint432 m M t)/2)‖≤Real.sqrt (m+M+1):=by
  let z:=actualOldNativeRootContourPoint432 m M t
  have hz:0<z.re:=(actualOldNativeRootContourPointBounds432 m M t hm hmM).1
  have hn:z≠0:=by intro h;rw [h,Complex.zero_re] at hz;exact (lt_irrefl 0) hz
  have he:Complex.exp (Complex.log z/2)=z^(((1/2:ℝ):ℂ)):=by
    rw [Complex.cpow_def_of_ne_zero hn]
    push_cast
    congr 1
    ring
  change ‖Complex.exp (Complex.log z/2)‖≤_
  rw [he,Complex.norm_cpow_real,←Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (actualOldNativeRootContourPointBounds432 m M t hm hmM).2

theorem actualOldNativePositiveRootEntryBound432 {I:Type}[Fintype I][DecidableEq I]
    (B:HistMomentum→Matrix I I ℂ)(m M K:ℝ)(hm:0<m)(hmM:m≤M)(hK:0≤K)
    (p:HistMomentum)(hInv:∀t∈Set.Icc (0:ℝ) 1,∀a b,
      ‖(actualOldNativeRootContourMatrix432 B m M p t)⁻¹ a b‖≤K)(a b:I):
    ‖actualPositiveContourRoot m M B p a b‖≤Real.sqrt (m+M+1)*K*(M/2):=by
  have hM0:0≤M:=hm.le.trans hmM
  have hInt:∀t∈Set.uIoc (0:ℝ) 1,
      ‖actualOldNativeRootContourIntegrand432 B m M a b (p,(t:ℂ))‖≤Real.sqrt (m+M+1)*K*(M/2):=by
    intro t ht
    have ht':t∈Set.Icc (0:ℝ) 1:=by
      rw [←Set.uIcc_of_le (by norm_num:(0:ℝ)≤1)]
      exact Set.uIoc_subset_uIcc ht
    have he:‖Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖=1:=by
      rw [Complex.norm_exp]
      have hh:((2*Real.pi:ℂ)*Complex.I*(t:ℂ)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
      rw [hh,Real.exp_zero]
    unfold actualOldNativeRootContourIntegrand432
    dsimp only
    change ‖Complex.exp (Complex.log (actualOldNativeRootContourPoint432 m M t)/2)*
      (actualOldNativeRootContourMatrix432 B m M p t)⁻¹ a b *
      ((M/2:ℝ):ℂ)*Complex.exp ((2*Real.pi:ℂ)*Complex.I*(t:ℂ))‖≤_
    rw [norm_mul,norm_mul,norm_mul,he,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤M/2 by linarith)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (actualOldNativeRootContourSqrtBound432 m M t hm hmM) (hInv t ht' a b) (norm_nonneg _) (Real.sqrt_nonneg _))
      (by positivity)
  change ‖∫t in (0:ℝ)..1,actualOldNativeRootContourIntegrand432 B m M a b (p,(t:ℂ))‖≤_
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hInt

theorem actualOldNativePositiveRootSeam432 {I:Type}[Fintype I][DecidableEq I]
    (B:HistMomentum→Matrix I I ℂ)(m M w:ℝ)(hS:ActualOldNativeMatrixSeam432 B w):
    ActualOldNativeMatrixSeam432 (actualPositiveContourRoot m M B) w:=by
  intro p i hp hq
  have he:=hS p i hp hq
  ext a b
  unfold actualPositiveContourRoot
  simp only [he]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePositiveRootEntryBound432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePositiveRootSeam432
