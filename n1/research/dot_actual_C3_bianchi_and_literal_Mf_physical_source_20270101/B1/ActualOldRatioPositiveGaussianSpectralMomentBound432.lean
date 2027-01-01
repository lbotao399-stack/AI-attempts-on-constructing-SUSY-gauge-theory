import ActualOldRatioPositiveGaussianQuadraticPartition432

/-! Fixed actual original positive Gaussian precision Q=P^-1,
Q has actual orthogonal diagonalization λ. The strict
spectral reserve λ_i≥1/s² >2t prices its quadratic moment
by one common determinant factor per true coordinate.
Only a positive estimate, not a new physical law. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap MeasureTheory Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (Q U:Matrix I I ℝ)(λ:I→ℝ)
variable (hU:U.transpose*U=1)(hU':U*U.transpose=1)
variable (hQ:Q=U*Matrix.diagonal λ*U.transpose)
variable (t s2:ℝ)(hs2:0<s2)(ht:0≤t)(hReserve:2*t*s2<1)
variable (hλ:∀i,1/s2≤λ i)

theorem actualOldRatioGaussianShiftDiagonal432:
    Q-(2*t)•(1:Matrix I I ℝ)=U*Matrix.diagonal (fun i=>λ i-2*t)*U.transpose:=by
  rw [hQ]
  have hD:Matrix.diagonal (fun i:I=>λ i-2*t)=
      Matrix.diagonal λ-(2*t)•(1:Matrix I I ℝ):=by
    ext i j
    by_cases hij:i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  rw [hD,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hU']

theorem actualOldRatioGaussianDetDiagonal432:
    Q.det=∏i:I,λ i:=by
  have hdet:=congrArg Matrix.det hU'
  simp [Matrix.det_mul] at hdet
  rw [hQ,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  rw [mul_comm U.det,←mul_assoc,hdet,mul_one]

theorem actualOldRatioGaussianShiftDetDiagonal432:
    (Q-(2*t)•(1:Matrix I I ℝ)).det=∏i:I,(λ i-2*t):=by
  exact actualOldRatioGaussianDetDiagonal432
    (Q-(2*t)•(1:Matrix I I ℝ)) U (fun i=>λ i-2*t) hU'
    (actualOldRatioGaussianShiftDiagonal432 Q U λ hU' hQ t)

theorem actualOldRatioGaussianDetWeightBound432:
    Real.sqrt Q.det/Real.sqrt (Q-(2*t)•(1:Matrix I I ℝ)).det≤
      (Real.sqrt ((1-2*t*s2)⁻¹))^(Fintype.card I):=by
  have hα:0<1-2*t*s2:=by linarith
  have hL:∀i,0<λ i:=fun i=>(one_div_pos.mpr hs2).trans_le (hλ i)
  have hLt:∀i,0<λ i-2*t:=by
    intro i
    have hh:2*t<1/s2:=(lt_div_iff₀ hs2).mpr (by linarith)
    exact sub_pos.mpr (hh.trans_le (hλ i))
  have hOne (i:I):λ i/(λ i-2*t)≤(1-2*t*s2)⁻¹:=by
    have he:1≤s2*λ i:=by
      calc
        _=s2*(1/s2):=by field_simp
        _≤_:=mul_le_mul_of_nonneg_left (hλ i) hs2.le
    apply (le_div_iff₀ (hLt i)).mpr
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hα).mpr
    nlinarith [mul_le_mul_of_nonneg_left he (show 0≤2*t by positivity)]
  rw [actualOldRatioGaussianDetDiagonal432 Q U λ hU' hQ,
    actualOldRatioGaussianShiftDetDiagonal432 Q U λ hU' hQ t,
    Real.sqrt_prod _ (fun i _=>(hL i).le),
    Real.sqrt_prod _ (fun i _=>(hLt i).le)]
  rw [←Finset.prod_div_distrib]
  calc
    _≤∏i:I,Real.sqrt ((1-2*t*s2)⁻¹):=by
      apply Finset.prod_le_prod (fun i _=>by positivity)
      intro i _
      rw [←Real.sqrt_div (hL i).le]
      exact Real.sqrt_le_sqrt (hOne i)
    _=_:=by simp

theorem actualOldRatioGaussianSpectralMomentBound432
    (hPD:Q.PosDef)(hShift:(Q-(2*t)•(1:Matrix I I ℝ)).PosDef):
    ‖∫z:I→ℝ,(Real.exp(t*(∑i:I,(z i)^2)):ℂ)*actualComplexDensity Q 1 z‖≤
      (Real.sqrt ((1-2*t*s2)⁻¹))^(Fintype.card I):=by
  rw [actualOldRatioPositiveGaussianQuadraticMomentExact432 Q t hPD hShift,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact actualOldRatioGaussianDetWeightBound432 Q U λ hU' hQ t s2 hs2 ht hReserve hλ

end
end Step17Source.Occupied.Marked
