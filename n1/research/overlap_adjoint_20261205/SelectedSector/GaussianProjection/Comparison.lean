import GaussianProjection.Active

/-! Absolute integrability under the complex density is equivalent to integrability under its real comparison probability. The scalar change of mass is dimension dependent. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

omit [DecidableEq G] in
theorem denominator (hb : 0 < β.re) (n : ℕ) : 0 < (‖β‖/β.re)^((n:ℝ)/2) := by
  have u : 0 < ‖β‖ := norm_pos_iff.mpr fun w => by simp [w] at hb
  exact Real.rpow_pos_of_pos (by positivity) _

theorem measurable_complex (Q : Matrix G G ℝ) (β : ℂ) :
    Measurable (originalJoinedDensity944 Q β) := by
  have e := originalRealQuadraticMeas944 Q
  unfold originalJoinedDensity944
  fun_prop

theorem integrability (p : Q.PosDef) (hb : 0 < β.re) {f : (G → ℝ) → ℂ} (hf : Measurable f) :
    Integrable (fun z => originalJoinedDensity944 Q β z * f z) ↔
      Integrable f (originalGaussianMeasure944 (β.re • Q)) := by
  have c := originalPositiveCovarianceScale944 p hb
  have v : Measurable (fun z => originalJoinedDensity944 Q β z * f z) :=
    (measurable_complex Q β).mul hf
  rw [← integrable_norm_iff v.aestronglyMeasurable,← integrable_norm_iff hf.aestronglyMeasurable,
    density c,integrable_withDensity_iff_integrable_smul' (measurable _).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have eq (z : G → ℝ) : ‖originalJoinedDensity944 Q β z‖ =
      (‖β‖/β.re)^((Fintype.card G:ℝ)/2) * normalized (β.re • Q) z :=
    originalComplexDensityMagnitude944 Q p β hb z
  simp only [norm_mul,eq,mul_assoc,ENNReal.toReal_ofReal (positive c _).le,smul_eq_mul]
  exact integrable_const_mul_iff (denominator hb (Fintype.card G)).ne'.isUnit _

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.denominator
#print axioms XuGap.GaussianProjection.measurable_complex
#print axioms XuGap.GaussianProjection.integrability
