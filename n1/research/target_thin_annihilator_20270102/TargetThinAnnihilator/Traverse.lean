import TargetThinAnnihilator.Deletions

/-! Crossing the auxiliary letter past a complete stencil. An invisible test stays invisible after adjoining a raw generator. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem push_left (i : n) (P : Rows n) :
    left i * product P = parity P • (product P * left i) := by
  have l (u : n → ℂ) : left i * letter u = -(letter u * left i) := by
    simp only [left, letter, X, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      gen_center, smul_neg, Finset.sum_neg_distrib]
  induction P with
  | nil => simp [product, parity]
  | cons u P ih =>
    have h : product (u :: P) = letter u * product P := by simp [product]
    have e : parity (u :: P) = -parity P := by simp [parity, pow_succ]
    rw [e, h, ← mul_assoc, l, neg_mul, mul_assoc, ih, mul_smul_comm, neg_smul, mul_assoc]

theorem center_zero {W : Grass n}
    (h : ∀ P, read C B (subst second W * product P) = 0) (i : n) (P : Rows n) :
    read C B (subst second W * (center i * product P)) = 0 := by
  have hx := h (Pi.single i 1 :: P)
  have e : product (Pi.single i 1 :: P) = X i * product P := by
    simp [product, letter, Pi.single_apply]
  rw [e, X, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem adjoin (a : Cᵀ = -C) (s : C * C = -1)
    {W : Grass n} (h : ∀ P, read C B (subst second W * product P) = 0)
    (i : n) (P : Rows n) :
    read C B (subst second (W * gen i) * product P) = 0 := by
  rw [map_mul (subst second), second_gen, mul_assoc]
  have k := center_zero h i P
  rw [center, add_mul, mul_add, map_add, push_left, mul_smul_comm, map_smul,
    ← mul_assoc, auxiliary_zero a s B h, smul_zero, zero_add] at k
  exact k

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.push_left
#print axioms TargetThinAnnihilator.center_zero
#print axioms TargetThinAnnihilator.adjoin
