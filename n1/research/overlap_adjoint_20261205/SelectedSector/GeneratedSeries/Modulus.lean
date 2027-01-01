import GeneratedSeries.Integral

/-! The exact dimension cost when absolute values are taken before projecting the complex density. -/
namespace XuGap.GeneratedSeries
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid GaussianProjection
open scoped ENNReal
variable {G I : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    {C Q : Matrix G G ℝ} {β : ℂ} {g : ℝ}

def loss (β : ℂ) (n : ℕ) := (‖β‖/β.re)^((n:ℝ)/2)

theorem modulus (p : Q.PosDef) (hb : 0 < β.re) (f : (G → ℝ) → ℂ) :
    (∫ z, ‖originalJoinedDensity944 Q β z * f z‖) =
      loss β (Fintype.card G) * (∫ z, ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) := by
  have c := originalPositiveCovarianceScale944 p hb
  have eq (z : G → ℝ) : ‖originalJoinedDensity944 Q β z‖ =
      loss β (Fintype.card G) * normalized (β.re • Q) z :=
    originalComplexDensityMagnitude944 Q p β hb z
  rw [density c,integral_withDensity_eq_integral_toReal_smul (measurable _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [norm_mul,eq,mul_assoc,ENNReal.toReal_ofReal (positive c _).le,smul_eq_mul,
    integral_const_mul]

theorem full_modulus (p : C.PosDef) (loc : I ↪ G) (hb : 0 < β.re) (hg : 0 < g)
    {f : (I → ℝ) → ℂ} (hf : Measurable f) :
    (∫ z, ‖originalJoinedDensity944 (g^2 • C⁻¹) β z * f (z ∘ loc)‖) =
      loss β (Fintype.card G) / loss β (Fintype.card I) *
        ∫ x, ‖originalJoinedDensity944 (g^2 • (C.submatrix loc loc)⁻¹) β x * f x‖ := by
  have h : Measurable (fun z : G → ℝ => z ∘ loc) := by fun_prop
  rw [modulus (originalPositiveCovarianceScale944 p.inv (pow_pos hg 2)) hb,
    modulus (originalPositiveCovarianceScale944 (p.submatrix loc.injective).inv (pow_pos hg 2)) hb,
    smul_smul,smul_smul,← scaled_project p loc (mul_pos hb (pow_pos hg 2)),
    integral_map h.aemeasurable hf.norm.aestronglyMeasurable,← mul_assoc,
    div_mul_cancel₀ _ (show loss β (Fintype.card I) ≠ 0 from (denominator hb _).ne')]

end
end XuGap.GeneratedSeries
#print axioms XuGap.GeneratedSeries.loss
#print axioms XuGap.GeneratedSeries.modulus
#print axioms XuGap.GeneratedSeries.full_modulus
