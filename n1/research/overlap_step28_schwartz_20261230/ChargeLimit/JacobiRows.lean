import ChargeLimit.JacobiMask

/-! The ordered replacement construction leaves exactly the unchosen
principal block. A singleton tail or a forced repeat is treated separately. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

lemma replace_inside (p q i j : n) (h : i = p ∨ i = q) (A B : Matrix n n ℂ) :
    replacePair p q A i j = replacePair p q B i j := by
  rcases h with rfl|rfl <;>
    simp [replacePair,compress,Paper.drop,diagonal_mul,mul_diagonal]

lemma replace_outside (p q i j : n) (hp : i ≠ p) (hq : i ≠ q) (A : Matrix n n ℂ) :
    replacePair p q A i j = if j = p ∨ j = q then 0 else A i j := by
  simp only [replacePair,compress,Paper.drop,diagonal_transpose,diagonal_mul,mul_diagonal,
    Matrix.add_apply,twin,spike,Matrix.of_apply,if_neg hp,if_neg hq]
  split_ifs <;> simp_all

def Rows (l : List n) : Prop :=
  ∀ (A B : Matrix n n ℂ) (i j : n), fill l A i j =
    if i ∈ l then fill l B i j else if j ∈ l then 0 else A i j

lemma rows (l : List n) : (∀ A : Matrix n n ℂ, fill l A = 0) ∨ Rows l := by
  induction l using List.twoStepInduction with
  | nil => exact Or.inr (by simp [Rows,fill])
  | singleton => exact Or.inl (by simp [fill])
  | cons_cons p q l ih _ =>
    by_cases hp : p ∈ q::l
    · exact Or.inl (by simp [fill,hp])
    rcases ih with h|h
    · exact Or.inl (by simp [fill,hp,h])
    right
    intro A B i j
    rw [fill,fill,if_neg hp,if_neg hp]
    by_cases hi : i ∈ l
    · simp only [List.mem_cons,hi,or_true,if_true]
      rw [h _ (replacePair p q B) i j,if_pos hi]
    rw [h _ 0 i j,if_neg hi,h _ 0 i j,if_neg hi]
    by_cases hj : j ∈ l
    · simp [hj]
    by_cases he : i = p ∨ i = q
    · have hm : i ∈ p::q::l := by simp [hi,he]
      rw [if_pos hm,replace_inside p q i j he A B]
    obtain ⟨hi₁,hi₂⟩ := not_or.mp he
    simp [hi,hj,hi₁,hi₂,replace_outside p q i j hi₁ hi₂]

end ChargeLimit.Jacobi
