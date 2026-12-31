import ChargeLimit.MinorVacuum

/-! Determinant bound by the eigenvalues with multiplicity. No
diagonalization, hence no normality, is required. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n]

lemma prod_unit (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ ≤ 1) : ‖s.prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact mul_le_one₀ (h z (Multiset.mem_cons_self _ _)) (norm_nonneg _)
      (ih fun w hw => h w (Multiset.mem_cons_of_mem hw))

theorem det_bound [Nonempty n] {A : Matrix n n ℂ} (h : ‖A‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_eq_prod_roots_charpoly]
  refine prod_unit _ fun z hz => ?_
  have he : z ∈ spectrum ℂ A :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hz)
  exact (spectrum.norm_le_norm_of_mem he).trans h

theorem vacuum_bound {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1) :
    ‖berezin (gaussian A) / massIntegral N‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [norm_sq ha,one_pow]
  exact det_bound h

lemma norm_of_unitary [Nonempty n] {A : Matrix n n ℂ} (ha : star A * A = 1) :
    ‖A‖ = 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [show Aᴴ * A = 1 from ha,norm_one] at e
  nlinarith [norm_nonneg A]

end ChargeLimit.Minor
