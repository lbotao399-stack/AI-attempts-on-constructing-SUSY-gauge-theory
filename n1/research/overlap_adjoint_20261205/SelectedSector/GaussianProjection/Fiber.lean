import GaussianProjection.Normalized

/-! Integrating the complementary coordinates of the original complex density gives precisely the principal covariance, with the actual partition functions. -/
namespace XuGap.GaussianProjection
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}

theorem fiber (p : V.PosDef) (hb : 0 < β.re) (x : I → ℝ) :
    (∫ y : J → ℝ, originalJoinedDensity944 V⁻¹ β (Sum.elim x y)) =
      originalJoinedDensity944 (V.toBlocks₁₁)⁻¹ β x := by
  have pd := p.inv
  have adj : ((V⁻¹).toBlocks₁₂)ᴴ = (V⁻¹).toBlocks₂₁ := by
    ext i j
    exact congrFun (congrFun pd.1.eq (.inr i)) (.inl j)
  have e : fromBlocks (V⁻¹).toBlocks₁₁ (V⁻¹).toBlocks₁₂ ((V⁻¹).toBlocks₁₂)ᴴ (V⁻¹).toBlocks₂₂ = V⁻¹ := by
    rw [adj,Matrix.fromBlocks_toBlocks]
  have inv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp p.isUnit)
  have d : (V⁻¹).toBlocks₂₂.PosDef := pd.submatrix Sum.inr_injective
  have h := originalComplexMarginalNormalized944 _ _ _ d V
    (e.symm ▸ pd) (by rw [e]; exact inv) β hb x
  rw [e] at h
  exact h

theorem real_fiber (p : V.PosDef) (x : I → ℝ) :
    (∫ y : J → ℝ, normalized V⁻¹ (Sum.elim x y)) = normalized V.toBlocks₁₁⁻¹ x := by
  have h := fiber p (β:=1) (by norm_num) x
  simp only [unit,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

theorem marginal_density (p : V.PosDef) (x : I → ℝ) :
    (∫⁻ y : J → ℝ, ENNReal.ofReal (normalized V⁻¹ (Sum.elim x y))) =
      ENNReal.ofReal (normalized V.toBlocks₁₁⁻¹ x) := by
  have hf := real_fiber p x
  have u : V.toBlocks₁₁.PosDef := p.submatrix Sum.inl_injective
  have h : Integrable (fun y : J → ℝ => normalized V⁻¹ (Sum.elim x y)) := by
    by_contra hn
    exact (positive u.inv x).ne' (hf.symm.trans (integral_undef hn))
  rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun y =>
    (positive p.inv (Sum.elim x y)).le),hf]

end
end XuGap.GaussianProjection
#print axioms XuGap.GaussianProjection.fiber
#print axioms XuGap.GaussianProjection.real_fiber
#print axioms XuGap.GaussianProjection.marginal_density
