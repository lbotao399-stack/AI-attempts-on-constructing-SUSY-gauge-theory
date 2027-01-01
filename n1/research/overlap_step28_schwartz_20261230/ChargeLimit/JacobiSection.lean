import ChargeLimit.JacobiColumns
import ChargeLimit.JacobiRows
import ChargeLimit.MinorWords

/-! The signed order of the pairs is kept in the factor at the identity.
Its norm is at most one in every dimension. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

theorem factor (hr : Rows l) (A : Matrix n n ℂ) : fill l A = sectionAt l A * fill l 1 := by
  have he : rest l * fill l 1 = rest l := by
    ext i j : 1
    rw [rest,diagonal_mul,diagonal_apply]
    by_cases hi : i ∈ l
    · simp [hi]
    rw [hr _ 0 i j,if_neg hi,if_neg hi,Matrix.one_apply]
    by_cases hij : i = j
    · simp [← hij,hi]
    simp [hij]
  rw [sectionAt,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,he]
  ext i j : 1
  rw [Matrix.add_apply,hr A 1 i j,rest,mul_diagonal,diagonal_mul,Matrix.sub_apply]
  by_cases hi : i ∈ l
  · simp [hi]
  rw [hr _ 0 i j,if_neg hi,if_neg hi,if_neg hi]
  split <;> simp

theorem fill_bound [Nonempty n] (hl : l.Nodup) (hb : ‖B‖ ≤ 1)
    {s : ℂ} (hab : A * B = s • (1 : Matrix n n ℂ)) :
    ‖(fill l A).det‖ * ‖s‖ ^ l.length ≤ ‖A.det‖ := by
  rcases rows l with hz|hr
  · rw [hz,Matrix.det_zero,norm_zero,zero_mul]
    exact norm_nonneg _
  rw [factor hr A,Matrix.det_mul,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
    (det_bound (Minor.fill_bound l (by simp)))) (by positivity)) (section_bound hl hb hab)

variable {G R : FieldOp N} {b : ℝ}

theorem word_bound (ha : Gᵀ = -G) (hb : 0 ≤ b) (hg : ‖G.det‖ ≤ b^2) (hr : ‖R‖ ≤ 1)
    (e : G * R = (↑(t^2:ℝ):ℂ) • (1 : FieldOp N)) (l : List (Component N)) :
    t ^ l.length * ‖value G (word l)‖ ≤ b := by
  by_cases hl : l.Nodup
  · refine le_of_sq_le_sq (le_trans ?_ hg) hb
    rw [mul_pow,value,fill_exact,Minor.norm_sq (fill_alt l ha),mul_comm,← pow_mul,
      Nat.mul_comm, pow_mul]
    have h := fill_bound hl hr e
    rwa [Complex.norm_of_nonneg (sq_nonneg _)] at h
  rw [word_repeat hl,value,mul_zero,map_zero,zero_div,norm_zero,mul_zero]
  exact hb

end ChargeLimit.Jacobi
