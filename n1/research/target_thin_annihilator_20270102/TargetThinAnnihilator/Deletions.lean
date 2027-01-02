import TargetThinAnnihilator.Untwist

/-! A right test invisible to every centered row is also invisible after any ordered one-letter deletion. The prefix stays in the prescribed order. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem erased_zero (C B : Matrix n n ℂ) (j : n) (P : Rows n)
    (Y : Grass (n ⊕ n))
    (h : ∀ Q, read C B (Y * product Q) = 0) :
    read C B (Y * erase j P) = 0 := by
  induction P generalizing Y with
  | nil => simp [erase]
  | cons u P ih =>
    rw [erase, mul_sub, mul_smul_comm, ← mul_assoc, map_sub, map_smul, h, smul_zero]
    rw [ih, sub_zero]
    intro Q
    rw [mul_assoc]
    exact h (u :: Q)

theorem auxiliary_zero (a : Cᵀ = -C) (s : C * C = -1) (B : Matrix n n ℂ)
    {W : Grass n} (h : ∀ P, read C B (subst second W * product P) = 0)
    (P : Rows n) (i : n) :
    read C B (subst second W * product P * left i) = 0 := by
  change test C B (subst second W * product P) (left i) = 0
  rw [aux_test a s]
  refine Finset.sum_eq_zero fun j _ => ?_
  dsimp only
  rw [deriv_prefix, second_left, zero_mul, smul_zero, add_zero, deriv_product,
    mul_smul_comm, map_smul, erased_zero _ _ _ _ _ h, smul_zero, smul_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.erased_zero
#print axioms TargetThinAnnihilator.auxiliary_zero
