import TargetThinGluino.Response

/-! The centered operator coordinate is −i times the field coordinate. Inserting the unphased sum first isolates the contact matrix. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def center (i : n) : Grass (n ⊕ n) := left i + raw i
def X (i : n) : Grass (n ⊕ n) := (-Complex.I) • center i
def contact (C D : Matrix n n ℂ) := (1 - D) * (-C)

theorem contact_eq (s : C * C = -1) (D : Matrix n n ℂ) :
    contact C D = (1 - D) * C⁻¹ := by
  have inv : C⁻¹ = -C := Matrix.inv_eq_right_inv (by rw [mul_neg, s, neg_neg])
  rw [inv]
  rfl

theorem center_test (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (Y : Grass (n ⊕ n)) (Z : n → Grass (n ⊕ n))
    (hl : ∀ r, deriv (Sum.inl r) Y = Z r) (hr : ∀ r, deriv (Sum.inr r) Y = Z r)
    (i : n) :
    test C (C * D) Y (row D center i) =
      row (contact C D) (fun r => read C (C * D) (Z r)) i := by
  have de : row D center i = row D left i + row D raw i := by
    simp [center, row, smul_add, Finset.sum_add_distrib]
  rw [de, map_add, raw_test s b, row_map]
  simp only [aux_test a s, hl, hr]
  rw [← row_mul, contact, mul_neg, sub_mul, one_mul, neg_sub]
  simp only [row, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]

end
end TargetThinGluino

#print axioms TargetThinGluino.center
#print axioms TargetThinGluino.X
#print axioms TargetThinGluino.contact
#print axioms TargetThinGluino.contact_eq
#print axioms TargetThinGluino.center_test
