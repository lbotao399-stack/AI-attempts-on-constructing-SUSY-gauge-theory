import WindowJets.Floor

/-! Bound an inverse entry directly by the diagonal of the conjugated floor inequality. This argument is independent of the dimension and needs no determinant lower estimate. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}


theorem row_inverse (p : A.PosDef) (b : (A-m•(1 : Matrix G G ℝ)).PosSemidef) (j : G) :
    m * (∑ i, (A⁻¹ i j)^2) ≤ A⁻¹ j j := by
  have h := b.conjTranspose_mul_mul_same A⁻¹
  have e : A⁻¹ᴴ = A⁻¹ := p.inv.1
  rw [Matrix.mul_assoc,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,inverse_right p,
    Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul] at h
  have s := h.diag_nonneg (i := j)
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply] at s
  rw [sub_nonneg] at s
  rw [e] at s
  have sym (i : G) : A⁻¹ j i = A⁻¹ i j := by
    simpa only [Matrix.conjTranspose_apply,star_trivial] using
      congrArg (fun U : Matrix G G ℝ => U i j) e
  simpa only [sym,pow_two] using s

theorem inverse_entry (hm : 0 < m) (p : A.PosDef)
    (b : (A-m•(1 : Matrix G G ℝ)).PosSemidef) (i j : G) :
    ‖A⁻¹ i j‖ ≤ m⁻¹ := by
  have h (l : G) : m * (A⁻¹ l j)^2 ≤ A⁻¹ j j :=
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun k => (A⁻¹ k j)^2) (fun k _ => sq_nonneg _) (Finset.mem_univ l)) hm.le).trans
        (row_inverse p b j)
  have e : A⁻¹ j j ≤ m⁻¹ := by
    rw [← one_div m,le_div_iff₀ hm]
    nlinarith [mul_le_mul_of_nonneg_left (h j) hm.le, sq_nonneg (m*A⁻¹ j j - 1)]
  rw [Real.norm_eq_abs,abs_le]
  have a := (h i).trans e
  have eq := mul_inv_cancel₀ hm.ne'
  have e₁ := mul_le_mul_of_nonneg_left a hm.le
  constructor
  · rw [neg_le,← one_div m,le_div_iff₀ hm]
    nlinarith [sq_nonneg (m*A⁻¹ i j + 1)]
  rw [← one_div m,le_div_iff₀ hm]
  nlinarith [sq_nonneg (m*A⁻¹ i j - 1)]

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.row_inverse
#print axioms XuGap.WindowJets.inverse_entry
