import GroupedPaths.EndIdentities

/-! The auxiliary factor commutes with the actual projected domain. Its action on both physical blocks is explicit. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths Matrix
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J]
  [DecidableEq F] [DecidableEq G] [DecidableEq J] {α c R : ℝ}
  {V : Transfer Ω F G J} {T : Ω → Matrix J J ℂ}
  {Q : Ω → Matrix (F ⊕ G) J ℂ}

def fineFactor (F G : Type) [DecidableEq F] [DecidableEq G] (R : ℝ) :
    Matrix (F ⊕ G) (F ⊕ G) ℂ :=
  fromBlocks ((R:ℂ) • (1 : Matrix F F ℂ)) 0 0 (1 : Matrix G G ℂ)

theorem fine_inverse (hr : 0 < R) :
    fineFactor F G R * fineFactor F G R⁻¹ = 1 := by
  have nz := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [fineFactor, fineFactor, fromBlocks_multiply, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ nz, one_smul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,fromBlocks_one]

omit [Fintype J] [DecidableEq J] in
theorem fine_commute (R : ℝ) (x : Ω) :
    fineFactor F G R * V.projection x = V.projection x * fineFactor F G R := by
  simp only [Transfer.projection,occupiedPair,fineFactor,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,smul_zero]

omit [DecidableEq J] in
theorem fine_components (R : ℝ) (X : Matrix (F ⊕ G) J ℂ) (U : Matrix J J ℂ) :
    (fineFactor F G R * X * U).toRows₁ = ((R:ℂ) • X.toRows₁) * U ∧
    (fineFactor F G R * X * U).toRows₂ = X.toRows₂ * U := by
  have e : fineFactor F G R * X =
      fromRows ((R:ℂ) • X.toRows₁) X.toRows₂ := by
    conv_lhs => rhs; rw [← fromRows_toRows X]
    rw [fineFactor,fromBlocks_mul_fromRows,Matrix.smul_mul]
    simp only [Matrix.one_mul,Matrix.zero_mul,zero_add,add_zero]
  rw [e, fromRows_mul]
  exact ⟨rfl,rfl⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.fineFactor
#print axioms XuGap.SignedRows.fine_inverse
#print axioms XuGap.SignedRows.fine_commute
#print axioms XuGap.SignedRows.fine_components
