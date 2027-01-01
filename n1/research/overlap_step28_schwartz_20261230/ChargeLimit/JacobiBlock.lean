import ChargeLimit.JacobiMask

/-! Only the chosen diagonal block of the inverse will enter. The
corresponding block of any contraction is still contractive. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Jacobi
open Minor
variable {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ} {l : List n}

lemma select (l : List n) (v : n → ℂ) (i : n) :
    (chosen l *ᵥ v) i = if i ∈ l then v i else 0 := by
  rw [chosen,Matrix.mulVec_diagonal]
  split <;> simp

lemma other (l : List n) (v : n → ℂ) (i : n) :
    (rest l *ᵥ v) i = if i ∈ l then 0 else v i := by
  rw [rest,Matrix.mulVec_diagonal]
  split <;> simp

lemma split_energy (l : List n) (v : n → ℂ) :
    energy (rest l *ᵥ v) + energy (chosen l *ᵥ v) = energy v := by
  rw [energy,energy,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [select,other]
  split <;> simp

theorem block_norm (l : List n) (h : ‖B‖ ≤ 1) :
    ‖rest l + chosen l * B * chosen l‖ ≤ 1 := by
  apply energy_iff.mpr
  intro v
  let w := B *ᵥ (chosen l *ᵥ v)
  have he : energy ((rest l + chosen l * B * chosen l) *ᵥ v) =
      energy (rest l *ᵥ v) + energy (chosen l *ᵥ w) := by
    rw [Matrix.add_mulVec,← mulVec_mulVec,← mulVec_mulVec,energy,energy,energy,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply,other,select]
    split <;> simp
  have hn : 0 ≤ energy (rest l *ᵥ w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [he]
  exact (add_le_add_right (((le_add_of_nonneg_left hn).trans_eq (split_energy l w)).trans
    (energy_iff.mp h _)) _).trans_eq (split_energy l v)

theorem block_det [Nonempty n] (l : List n) (h : ‖B‖ ≤ 1) :
    ‖(rest l + B * chosen l).det‖ ≤ 1 := by
  have he : rest l + B * chosen l = 1 + (B - 1) * chosen l := by
    rw [Matrix.sub_mul,Matrix.one_mul,← together l]
    abel
  have hf : 1 + chosen l * (B - 1) * chosen l = rest l + chosen l * B * chosen l := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,chosen_sq,← together l]
    abel
  rw [he,← chosen_sq l,← Matrix.mul_assoc,Matrix.det_one_add_mul_comm,← Matrix.mul_assoc,hf]
  exact det_bound (block_norm l h)

end ChargeLimit.Jacobi
