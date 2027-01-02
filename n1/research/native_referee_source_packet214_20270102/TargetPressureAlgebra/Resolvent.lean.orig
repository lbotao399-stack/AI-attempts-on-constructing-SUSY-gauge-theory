import TargetThinPressure.Contraction

/-! The inverse appears at strictly positive real mass only. Both row estimates use the same resolvent. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

omit [DecidableEq ι] in
theorem gram_right (A B : Matrix ι ι ℂ) :
    (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
  rw [conjTranspose_mul]
  simp only [mul_assoc]

omit [DecidableEq ι] in
theorem gram_pencil (P Q : Matrix ι ι ℂ)
    (ho : Pᴴ * Q + Qᴴ * P = 0) (t : ℝ) :
    (P + t • Q)ᴴ * (P + t • Q) = Pᴴ * P + t ^ 2 • (Qᴴ * Q) := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial]
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc]
  rw [smul_add,← mul_smul,← sq, ← add_assoc,add_assoc _ (t • _) (t • _),← smul_add,
    add_comm (Qᴴ * P),ho,smul_zero,add_zero]

theorem paired_rows (P Q : Matrix ι ι ℂ) (t : ℝ) (ht : t ≤ 1) (hp : 0 ≤ t)
    (hu : Pᴴ * P + Qᴴ * Q = Rᴴ * R) (ho : Pᴴ * Q + Qᴴ * P = 0)
    (hi : P + t • Q = 1) (i : ι) :
    ‖vec P i‖ ≤ 1 ∧ ‖vec (t • R) i‖ ≤ 1 := by
  have g := gram_pencil P Q ho t
  rw [hi,conjTranspose_one,one_mul] at g
  refine ⟨row_contraction (sq_nonneg _) g.symm i,?_⟩
  apply row_contraction (B := P) (show 0 ≤ 1-t^2 by nlinarith)
  rw [conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    ← mul_smul,← sq,← hu,smul_add,sub_smul,one_smul]
  rw [g]
  abel

end
end TargetThinPressure

#print axioms TargetThinPressure.gram_right
#print axioms TargetThinPressure.gram_pencil
#print axioms TargetThinPressure.paired_rows
