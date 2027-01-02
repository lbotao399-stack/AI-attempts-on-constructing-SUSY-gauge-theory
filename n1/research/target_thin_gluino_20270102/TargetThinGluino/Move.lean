import TargetThinGluino.Slice

/-! Transport the inserted overlap row to the right through the ordered list. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem gen_center (p : n ⊕ n) (i : n) :
    gen p * center i = -(center i * gen p) := by
  rw [center, left, raw, mul_add, add_mul, gen_swap p, gen_swap p (Sum.inr i), neg_add]

theorem X_mul (i j : n) : X i * X j = -(X j * X i) := by
  have z : center i * center j = -(center j * center i) := by
    rw [show center i = left i + raw i from rfl, left, raw, add_mul, mul_add, gen_center, gen_center, neg_add]
  rw [X, X, smul_mul_assoc, mul_smul_comm, z, smul_neg, smul_neg,
    smul_mul_assoc, mul_smul_comm]

theorem push (D : Matrix n n ℂ) (i : n) (u : n → ℂ) :
    row D X i * letter u = -(letter u * row D X i) := by
  simp only [row, letter, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [X_mul j k, smul_neg, smul_neg, smul_comm]

theorem push_product (D : Matrix n n ℂ) (i : n) (w : Rows n) :
    row D X i * product w = parity w • (product w * row D X i) := by
  induction w with
  | nil => simp [product, parity]
  | cons u w ih =>
    have h : product (u :: w) = letter u * product w := by simp [product]
    have e : parity (u :: w) = -parity w := by simp [parity, pow_succ]
    rw [h, e, ← mul_assoc, push, neg_mul, mul_assoc, ih, mul_smul_comm,
      neg_smul, mul_assoc]

end
end TargetThinGluino

#print axioms TargetThinGluino.gen_center
#print axioms TargetThinGluino.X_mul
#print axioms TargetThinGluino.push
#print axioms TargetThinGluino.push_product
