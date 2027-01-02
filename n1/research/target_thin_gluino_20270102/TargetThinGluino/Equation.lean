import TargetThinGluino.Move

/-! The single gluino equation for arbitrary ordered complex rows. The two phases and the two signs have canceled. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem scale_X (D : Matrix n n ℂ) (i : n) :
    row D X i = (-Complex.I) • row D center i := by
  simp only [X, row, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem field_equation (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (i : n) (w : Rows n) :
    read C (C * D) (row D X i * product w) =
      read C (C * D) (row (contact C D) (fun r => erase r w) i) := by
  let Z := fun r => (parity w * Complex.I) • erase r w
  have h := center_test a s b (product w) Z
    (fun r => deriv_product (Sum.inl r) w) (fun r => deriv_product (Sum.inr r) w) i
  have f : row (contact C D) (fun r => read C (C * D) (Z r)) i =
      (parity w * Complex.I) • read C (C * D) (row (contact C D) (fun r => erase r w) i) := by
    rw [row_map]
    simp only [Z, row, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [push_product, map_smul]
  change parity w • test C (C * D) (product w) (row D X i) = _
  rw [scale_X, map_smul, h, f, smul_smul, smul_smul, mul_assoc,
    show parity w * (-Complex.I * (parity w * Complex.I)) = 1 by
      rw [show ∀ z : ℂ, z * (-Complex.I * (z * Complex.I)) =
          -(z * z) * (Complex.I * Complex.I) from fun z => by ring]
      rw [parity_sq, Complex.I_mul_I, neg_mul_neg, one_mul], one_smul]

end
end TargetThinGluino

#print axioms TargetThinGluino.scale_X
#print axioms TargetThinGluino.field_equation
