import GaussianProjection.Signed

/-! Real and complex transport at the precise scaled inverse used in the generated receiver. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

theorem scaled (p : C.PosDef) (loc : I ↪ G) (hb : 0 < β.re) {g : ℝ} (hg : 0 < g)
    {f : (I → ℝ) → ℂ} (hf : Measurable f)
    (h : Integrable (fun z => originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β z * f z)) :
    Integrable (fun z => originalJoinedDensity944 (g^2 • C⁻¹) β z * f (z ∘ loc)) ∧
      (∫ z, originalJoinedDensity944 (g^2 • C⁻¹) β z * f (z ∘ loc)) =
        ∫ x, originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β x * f x := by
  have v := originalPositiveCovarianceScale944 p (inv_pos.mpr (pow_pos hg 2))
  have eq : ((g^2)⁻¹ • C).submatrix loc loc = (g^2)⁻¹ • C.submatrix loc loc := rfl
  rw [← scale p (pow_pos hg 2),← scale (p.submatrix loc.injective) (pow_pos hg 2),← eq]
  rw [← scale (p.submatrix loc.injective) (pow_pos hg 2),← eq] at h
  exact signed v loc hb hf h

theorem real_norm (p : Q.PosDef) {g : ℝ} (hg : 0 < g)
    {f : (G → ℝ) → ℂ} (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 Q) =
      ∫⁻ z, ENNReal.ofReal ‖originalJoinedDensity944 (g^2 • Q) (((g^2)⁻¹ : ℝ) : ℂ) z * f z‖ := by
  rw [← GeneratedRatios.real_measure p hg,lintegral_withDensity_eq_lintegral_mul _
    (measurable_complex _ _).norm.ennreal_ofReal hf.norm.ennreal_ofReal]
  simp only [Pi.mul_apply,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]

theorem real_read (p : Q.PosDef) {g : ℝ} (hg : 0 < g) (f : (G → ℝ) → ℂ) :
    (∫ z, f z ∂originalGaussianMeasure944 Q) =
      ∫ z, originalJoinedDensity944 (g^2 • Q) (((g^2)⁻¹ : ℝ) : ℂ) z * f z := by
  rw [density p,integral_withDensity_eq_integral_toReal_smul (measurable Q).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (positive p _).le,GeneratedRatios.real_density _ hg,Complex.real_smul]
  rfl

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.scaled
#print axioms XuGap.GaussianProjection.real_norm
#print axioms XuGap.GaussianProjection.real_read
