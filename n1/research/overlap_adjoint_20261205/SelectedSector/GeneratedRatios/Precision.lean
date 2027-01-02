import GeneratedRatios.Payload

/-! The native complex integral uses the scaled precision on Z. At the positive real coupling its absolute Gaussian law has exactly the inherited covariance. -/
namespace XuGap.GeneratedRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C Q : Matrix ι ι ℝ}
  {β : ℂ} {g K s : ℝ}

theorem precision (hc : C.PosDef) (hg : 0 < g) (hb : 0 < β.re)
    (bound : (K • (1 : Matrix ι ι ℝ) - C).PosSemidef) (hk : 0 < K)
    (le : (β.re*g^2)⁻¹ ≤ s) :
    (g^2 • C⁻¹).PosDef ∧
      (β.re • (g^2 • C⁻¹))*((β.re*g^2)⁻¹ • C) = 1 ∧
      ((s*K) • (1 : Matrix ι ι ℝ) - (β.re*g^2)⁻¹ • C).PosSemidef ∧ 0 < s*K := by
  have p : 0 < β.re*g^2 := by positivity
  have b := bound.smul (inv_pos.mpr p).le
  rw [smul_sub,smul_smul] at b
  refine ⟨originalPositiveCovarianceScale944 hc.inv (by positivity),?_,
    RatioWords.loosen b (mul_le_mul_of_nonneg_right le hk.le),mul_pos ((inv_pos.mpr p).trans_le le) hk⟩
  rw [smul_smul,smul_mul_assoc,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ p.ne',one_smul]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hc.isUnit)

omit [DecidableEq ι] in
theorem real_exp (Q : Matrix ι ι ℝ) (hg : 0 < g) (z : ι → ℝ) :
    Complex.exp (-(((g^2)⁻¹ : ℝ) : ℂ)*(originalRealQuadratic944 (g^2 • Q) z:ℂ)/2) =
      ((Real.exp (-originalRealQuadratic944 Q z/2) : ℝ) : ℂ) := by
  rw [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    originalRealQuadratic944,Complex.ofReal_exp]
  congr 1
  push_cast
  have hn : (g:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp

omit [DecidableEq ι] in
theorem real_partition (Q : Matrix ι ι ℝ) (hg : 0 < g) :
    originalComplexPartition944 (g^2 • Q) (((g^2)⁻¹ : ℝ) : ℂ) =
      (originalGaussianPartition944 Q : ℂ) := by
  unfold originalComplexPartition944 originalGaussianPartition944
  simp_rw [real_exp Q hg]
  exact integral_complex_ofReal

end
end XuGap.GeneratedRatios
#print axioms XuGap.GeneratedRatios.precision
#print axioms XuGap.GeneratedRatios.real_exp
#print axioms XuGap.GeneratedRatios.real_partition
