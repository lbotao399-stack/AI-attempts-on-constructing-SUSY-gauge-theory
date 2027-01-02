import RatioGas.Actual

/-! Pass from the actual zero cross covariance to both inverse blocks and the product of the two original normalized densities. -/
namespace XuGap.IndependentRatios
noncomputable section
open scoped BigOperators

open MeasureTheory Matrix MagneticGrid
open scoped ENNReal
variable {G I J : Type} [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {C Q : Matrix G G ℝ} {β : ℂ}
variable {V : Matrix (I ⊕ J) (I ⊕ J) ℝ}

theorem blocks (p : V.PosDef) (d : ∀ i j, V (.inl i) (.inr j) = 0) :
    V⁻¹ = fromBlocks V.toBlocks₁₁⁻¹ 0 0 V.toBlocks₂₂⁻¹ := by
  have h₁ : V.toBlocks₁₁.PosDef := p.submatrix Sum.inl_injective
  have h₂ : V.toBlocks₂₂.PosDef := p.submatrix Sum.inr_injective
  have b : V.toBlocks₁₂ = 0 := Matrix.ext d
  have c : V.toBlocks₂₁ = 0 := by
    ext i j
    change V (.inr i) (.inl j) = 0
    have e := congrFun (congrFun p.1.eq (.inr i)) (.inl j)
    simpa only [Matrix.conjTranspose_apply,star_trivial,d] using e.symm
  have e := Matrix.fromBlocks_toBlocks V
  rw [b,c] at e
  apply Matrix.inv_eq_right_inv
  conv_lhs => lhs; rw [← e]
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,
    WindowJets.inverse_right h₁,WindowJets.inverse_right h₂,Matrix.fromBlocks_one]

theorem density (p : V.PosDef) (d : ∀ i j, V (.inl i) (.inr j) = 0)
    (hb : 0 < β.re) (x : I → ℝ) (y : J → ℝ) :
    originalJoinedDensity944 V⁻¹ β (Sum.elim x y) =
      originalJoinedDensity944 V.toBlocks₁₁⁻¹ β x *
      originalJoinedDensity944 V.toBlocks₂₂⁻¹ β y := by
  have b := blocks p d
  have p₂ : V.toBlocks₂₂⁻¹.PosDef := (p.submatrix Sum.inr_injective).inv
  have u := originalComplexPartitionFactor944 V.toBlocks₁₁⁻¹ (0:Matrix I J ℝ)
    V.toBlocks₂₂⁻¹ p₂ (by rw [Matrix.conjTranspose_zero,← b]; exact p.inv) β hb
  have v := originalSchurSquare944 V.toBlocks₁₁⁻¹ (0:Matrix I J ℝ) V.toBlocks₂₂⁻¹ p₂ x y
  have h : originalSchur944 V.toBlocks₁₁⁻¹ (0:Matrix I J ℝ) V.toBlocks₂₂⁻¹ = V.toBlocks₁₁⁻¹ :=
    by simp [originalSchur944]
  rw [h,Matrix.conjTranspose_zero,← b] at u
  rw [h,Matrix.conjTranspose_zero,Matrix.mul_zero,Matrix.zero_mulVec,zero_add,← b] at v
  unfold originalJoinedDensity944
  rw [u,v,← mul_div_mul_comm,← Complex.exp_add]
  push_cast
  congr 2
  ring

end
end XuGap.IndependentRatios
#print axioms XuGap.IndependentRatios.blocks
#print axioms XuGap.IndependentRatios.density
