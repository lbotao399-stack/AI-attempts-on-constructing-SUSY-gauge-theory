import TargetThinGluino.MainTerm

/-! Exact right derivative in the original variables. The overlap matrix drops out of the contact coefficient. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def cutRow (C : Matrix n n ℂ) (i : n) (W : Grass n) :=
  row C (fun j => deriv j W) i

theorem right_contact (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (i : n) (P : Rows n) (W : Grass n) :
    read C (C * D) (subst second W * corrected C D i P) =
      Complex.I * read C (C * D) (subst second (cutRow C i W) * product P) := by
  have z : read C (C * D) (subst second W * (row D X i * product P)) =
      parity P • test C (C * D) (subst second W * product P) (row D X i) := by
    rw [push_product, mul_smul_comm, map_smul, ← mul_assoc]
    rfl
  rw [corrected, mul_sub, map_sub, z, scale_X, map_smul, prefix_test a s b, map_sub,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold cutRow
  have sign : parity P * parity P = 1 := parity_sq P
  generalize parity P = t at *
  generalize read C (C * D) (subst second W * hit (contact C D) i P) = x
  generalize read C (C * D) (subst second (row C (fun r => deriv r W) i) * product P) = y
  linear_combination (x + Complex.I * y) * sign - (t * t * x) * Complex.I_sq

end
end TargetThinGluino

#print axioms TargetThinGluino.cutRow
#print axioms TargetThinGluino.right_contact
