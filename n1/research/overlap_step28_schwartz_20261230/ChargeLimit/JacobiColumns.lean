import ChargeLimit.JacobiBlock

/-! Jacobi's complementary determinant identity in ambient coordinates.
A scaled right inverse suffices and the proof introduces no inverse matrix. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

def sectionAt (l : List n) (A : Matrix n n ℂ) :=
  1 + rest l * (A-1) * rest l

lemma section_det (l : List n) (A : Matrix n n ℂ) :
    (sectionAt l A).det = (A * rest l + chosen l).det := by
  have h : A * rest l + chosen l = 1 + (A-1) * rest l := by
    rw [Matrix.sub_mul,Matrix.one_mul,← together l]
    abel
  rw [sectionAt,Matrix.mul_assoc,Matrix.det_one_add_mul_comm,Matrix.mul_assoc,rest_sq,h]

theorem columns (hl : l.Nodup) {s : ℂ} (hab : A * B = s • (1 : Matrix n n ℂ)) :
    (sectionAt l A).det * s ^ l.length = A.det * (rest l + B * chosen l).det := by
  have he : (A * rest l + chosen l) * (rest l + s • chosen l) =
      A * (rest l + B * chosen l) := by
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_add,Matrix.mul_assoc,rest_sq,
      Matrix.mul_smul,Matrix.mul_assoc,apart,Matrix.mul_zero,smul_zero,add_zero,reverse,zero_add,
      Matrix.mul_smul,chosen_sq,← Matrix.mul_assoc,hab,Matrix.smul_mul,Matrix.one_mul]
  rw [section_det,← scaled hl,← Matrix.det_mul,he,Matrix.det_mul]

theorem section_bound [Nonempty n] (hl : l.Nodup) (hb : ‖B‖ ≤ 1)
    {s : ℂ} (hab : A * B = s • (1 : Matrix n n ℂ)) :
    ‖(sectionAt l A).det‖ * ‖s‖ ^ l.length ≤ ‖A.det‖ := by
  rw [← norm_pow,← norm_mul,columns hl hab,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (block_det l hb)

end ChargeLimit.Jacobi
