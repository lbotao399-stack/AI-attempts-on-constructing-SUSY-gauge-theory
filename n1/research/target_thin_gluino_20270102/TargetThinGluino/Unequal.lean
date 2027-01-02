import TargetThinGluino.Equation
import TargetThinGluino.Prefix

/-! Allow the two right derivatives to differ. Only the difference carries the local matrix C. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem split_test (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (Y : Grass (n ⊕ n)) (Z F : n → Grass (n ⊕ n))
    (hl : ∀ r, deriv (Sum.inl r) Y = Z r) (hr : ∀ r, deriv (Sum.inr r) Y = Z r + F r)
    (i : n) :
    test C (C * D) Y (row D center i) =
      read C (C * D) (row (contact C D) Z i - row C F i) := by
  have de : row D center i = row D left i + row D raw i := by
    simp [center, row, smul_add, Finset.sum_add_distrib]
  rw [de, map_add, raw_test s b, row_map, map_sub, row_map, row_map]
  simp only [aux_test a s, hl, hr, map_add]
  rw [← row_mul, contact, mul_neg, sub_mul, one_mul, neg_sub]
  simp only [row, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, smul_add,
    Finset.sum_add_distrib]
  abel

end
end TargetThinGluino

#print axioms TargetThinGluino.split_test
