import Paper.Semidefinite

/-! # Reversing a set of the ordered spin pairs

The diagonal involution changes both slots of each selected pair.
Its Pfaffian sign is computed by changing just the first slot in
the congruence. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {ι n : Type} [DecidableEq ι] [DecidableEq n]
variable (e : ι × Bool ≃ n) (s : Finset ι)

/-- Projection onto both components of the selected pairs. -/
def mask : Matrix n n ℂ :=
  diagonal (fun p => if (e.symm p).1 ∈ s then 1 else 0)

/-- Reflect both components. -/
def reflect : Matrix n n ℂ :=
  diagonal (fun p => if (e.symm p).1 ∈ s then -1 else 1)

lemma reflect_eq : reflect e s = 1 - (2:ℝ) • mask e s := by
  ext i j
  by_cases h : i=j
  · subst i; simp [reflect,mask]; split <;> norm_num
  simp [reflect,mask,diagonal_apply_ne _ h,Matrix.one_apply_ne h]

variable [Fintype n] in
lemma involution : reflect e s * reflect e s = 1 := by
  rw [reflect,diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst i; simp; split <;> simp
  simp [diagonal_apply_ne _ h,Matrix.one_apply_ne h]

lemma symmetric : (reflect e s)ᵀ=reflect e s := by simp [reflect]

lemma hermitian : IsSelfAdjoint (reflect e s) := by
  apply isHermitian_diagonal_of_self_adjoint
  funext i
  simp
  split <;> simp

variable [Fintype n] in
lemma preserves : reflect e s * pairing e = pairing e * reflect e s := by
  ext i j
  rw [reflect,diagonal_mul,mul_diagonal]
  by_cases h : (e.symm i).1=(e.symm j).1
  · rw [h,mul_comm]
  simp [pairing,h]

section
variable [Fintype ι] [Fintype n]

/-- Congruence by the change of sign of one slot per pair. -/
theorem sign : pfaffian e (pairing e * reflect e s) =
    (-1:ℂ)^s.card * pfaffian e (pairing e) := by
  let A : Matrix n n ℂ := diagonal (fun p =>
    if (e.symm p).2 then 1 else if (e.symm p).1 ∈ s then -1 else 1)
  have b : Aᵀ * pairing e * A = pairing e * reflect e s := by
    ext i j
    have t : Aᵀ=A := by simp [A]
    rw [t]
    obtain ⟨⟨p,a⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨q,b⟩,rfl⟩ := e.surjective j
    simp only [A,reflect,mul_diagonal,diagonal_mul,pairing_apply,Equiv.symm_apply_apply]
    by_cases h : p=q
    · subst q; cases a <;> cases b <;> simp [mul_comm]
    simp [h]
  have d : det A=(-1:ℂ)^s.card := by
    unfold A
    rw [det_diagonal,← e.prod_comp,Fintype.prod_prod_type]
    simp only [Fintype.prod_bool,Equiv.symm_apply_apply,if_true,
      Bool.false_eq_true,if_false,one_mul,Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
  rw [← b,pfaffian_congr,d]

lemma reference : pfaffian e (pairing e * reflect e s) ≠ 0 := by
  rw [sign]
  exact mul_ne_zero (by simp) (pfaffian_pairing e)

end

lemma mask_eq : mask e s = (1/2:ℝ) • ((1:Matrix n n ℂ)-reflect e s) := by
  rw [reflect_eq,sub_sub_cancel,smul_smul]
  norm_num

variable [Fintype n] in
lemma reflected_mask : reflect e s * mask e s = -mask e s := by
  rw [mask_eq,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,involution,← neg_sub 1,smul_neg]

end
end Paper.PairFlip
