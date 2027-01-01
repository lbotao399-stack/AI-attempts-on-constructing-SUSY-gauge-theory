import ChargeLimit.MinorFill

/-! Complementary coordinate projections for a list of insertions.
The scaling determinant uses the number of distinct indices. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

def chosen (l : List n) : Matrix n n ℂ := diagonal fun i => if i ∈ l then 1 else 0
def rest (l : List n) : Matrix n n ℂ := diagonal fun i => if i ∈ l then 0 else 1

omit [Fintype n] in
lemma together (l : List n) : rest l + chosen l = 1 := by
  rw [rest,chosen,diagonal_add,← diagonal_one']
  congr 1
  funext i
  simp only [Pi.one_apply]
  split <;> simp

lemma apart (l : List n) : rest l * chosen l = 0 := by
  rw [rest,chosen,diagonal_mul_diagonal,← diagonal_zero]
  congr 1
  funext i
  split <;> simp

lemma reverse (l : List n) : chosen l * rest l = 0 := by
  rw [rest,chosen,diagonal_mul_diagonal,← diagonal_zero]
  congr 1
  funext i
  split <;> simp

lemma chosen_sq (l : List n) : chosen l * chosen l = chosen l := by
  simpa only [Matrix.add_mul,apart,zero_add,one_mul] using
    congrArg (· * chosen l) (together l)

lemma rest_sq (l : List n) : rest l * rest l = rest l := by
  simpa only [Matrix.add_mul,reverse,add_zero,one_mul] using
    congrArg (· * rest l) (together l)

theorem scaled (hl : l.Nodup) (s : ℂ) :
    (rest l + s • chosen l).det = s ^ l.length := by
  have h : rest l + s • chosen l = diagonal (fun i => if i ∈ l.toFinset then s else 1) := by
    rw [rest,chosen,← diagonal_smul,diagonal_add]
    congr 1
    funext i
    simp only [List.mem_toFinset,Pi.smul_apply,smul_eq_mul]
    split <;> simp
  rw [h,Matrix.det_diagonal,← Finset.prod_filter]
  have he : Finset.univ.filter (· ∈ l.toFinset) = l.toFinset := by ext; simp
  rw [he,Finset.prod_const,List.toFinset_card_of_nodup hl]

end ChargeLimit.Jacobi
