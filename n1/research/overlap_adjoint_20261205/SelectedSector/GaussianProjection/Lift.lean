import GaussianProjection.Comparison

/-! No integrability on the full configuration space is assumed. The principal comparison law suffices in either direction. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}

theorem scale (p : C.PosDef) {u : ℝ} (h : 0 < u) : (u⁻¹ • C)⁻¹ = u • C⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_assoc,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ h.ne',one_smul]
  exact WindowJets.inverse_right p

theorem scaled_project (p : C.PosDef) (loc : I ↪ G) {u : ℝ} (h : 0 < u) :
    Measure.map (fun z : G → ℝ => z ∘ loc) (originalGaussianMeasure944 (u • C⁻¹)) =
      originalGaussianMeasure944 (u • (C.submatrix loc loc)⁻¹) := by
  rw [← scale p h,← scale (p.submatrix loc.injective) h]
  exact project (originalPositiveCovarianceScale944 p (inv_pos.mpr h)) loc

theorem integrable (p : C.PosDef) (loc : I ↪ G) (hb : 0 < β.re)
    {f : (I → ℝ) → ℂ} (hf : Measurable f) :
    Integrable (fun z => originalJoinedDensity944 C⁻¹ β z * f (z ∘ loc)) ↔
      Integrable (fun z => originalJoinedDensity944 (C.submatrix loc loc)⁻¹ β z * f z) := by
  have hm : Measurable (fun z : G → ℝ => z ∘ loc) := by fun_prop
  have he : Measurable (fun z : G → ℝ => f (z ∘ loc)) := hf.comp hm
  rw [integrability p.inv hb he,integrability (p.submatrix loc.injective).inv hb hf,
    ← scaled_project p loc hb,integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable]
  rfl

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.scale
#print axioms XuGap.GaussianProjection.scaled_project
#print axioms XuGap.GaussianProjection.integrable
