import VacuumRank.Subspaces

/-! Finite approximation on the original band. The price of the two
projected output spaces is additive, even if the observer stage and
the saturated source level differ. -/

namespace VacuumRank
open Matrix
variable {α ι : Type} [Fintype α] [Fintype ι]

theorem compression_rank (F G : Matrix α ι ℂ) (E K C : Matrix ι ι ℂ) :
    (F * E * K * C * Gᵀ).rank ≤ E.rank :=
  (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans
      (Matrix.rank_mul_le_right _ _)))

variable [DecidableEq α] [DecidableEq ι]

noncomputable def trim (P Q Z : Matrix α α ℂ) (F G : Matrix α ι ℂ)
    (E K C : Matrix ι ι ℂ) :=
  (1-P) * Z + P * Z * (1-Q)ᵀ + (P*F) * E * K * C * (Q*G)ᵀ

omit [DecidableEq ι] in
theorem trim_rank (P Q Z : Matrix α α ℂ) (F G : Matrix α ι ℂ)
    (E K C : Matrix ι ι ℂ) :
    (trim P Q Z F G E K C).rank ≤ (1-P).rank + (1-Q).rank + E.rank := by
  unfold trim
  refine (rank_plus _ _).trans (Nat.add_le_add ?_ (compression_rank _ _ _ _ _))
  refine (rank_plus _ _).trans (Nat.add_le_add (Matrix.rank_mul_le_left _ _) ?_)
  exact (Matrix.rank_mul_le_right _ _).trans_eq (Matrix.rank_transpose _)

theorem trim_error (P Q Z : Matrix α α ℂ) (F G : Matrix α ι ℂ)
    (E K T C : Matrix ι ι ℂ)
    (hz : Z = F * T * C * Gᵀ) (hk : P * F * K = P * F * T) :
    Z - trim P Q Z F G E K C = (P*F) * (1-E) * K * C * (Q*G)ᵀ := by
  have hs : Z - ((1-P) * Z + P * Z * (1-Q)ᵀ) = P * Z * Qᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    noncomm_ring
  have ha : P * Z * Qᵀ = (P*F) * K * C * (Q*G)ᵀ := by
    rw [hz, hk, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  unfold trim
  rw [← sub_sub, hs, ha, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.sub_mul]

/-- Existence on each history. The concentration estimate will eliminate
these witnesses before integration. -/
theorem rank_allowance (F G : Matrix α ι ℂ) (E K T C : Matrix ι ι ℂ)
    (Z : Matrix α α ℂ) (hz : Z = F * T * C * Gᵀ) {h : ℕ}
    (hr : (K-T).rank ≤ h) :
    ∃ P Q W : Matrix α α ℂ,
       (∀ i j, ‖P i j‖ ≤ 1) ∧ (∀ i j, ‖Q i j‖ ≤ 1) ∧
       P * F * K = P * F * T ∧ Q * G * K = Q * G * T ∧
       W.rank ≤ 2*h + E.rank ∧
       Z - W = (P*F) * (1-E) * K * C * (Q*G)ᵀ := by
  obtain ⟨P, hp, pr, pn⟩ := remove_columns (F * (K-T))
  obtain ⟨Q, hq, qr, qn⟩ := remove_columns (G * (K-T))
  rw [← Matrix.mul_assoc, Matrix.mul_sub, sub_eq_zero] at hp hq
  refine ⟨P, Q, trim P Q Z F G E K C, pn, qn, hp, hq, ?_,
    trim_error P Q Z F G E K T C hz hp⟩
  rw [two_mul]
  exact (trim_rank _ _ _ _ _ _ _ _).trans (Nat.add_le_add
    (Nat.add_le_add (pr.trans ((Matrix.rank_mul_le_right _ _).trans hr))
      (qr.trans ((Matrix.rank_mul_le_right _ _).trans hr))) le_rfl)

end VacuumRank

#print axioms VacuumRank.compression_rank
#print axioms VacuumRank.trim
#print axioms VacuumRank.trim_rank
#print axioms VacuumRank.trim_error
#print axioms VacuumRank.rank_allowance
