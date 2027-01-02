import TargetThinGluino.Word

/-! A right Grassmann derivative of a centered product, expressed using the ordered left deletion. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem deriv_center (p : n ⊕ n) (q : n) (Y : Grass (n ⊕ n)) :
    deriv p (Y * center q) =
      (if Sum.elim id id p = q then Y else 0) - deriv p Y * center q := by
  cases p with
  | inl r => by_cases h : r = q <;> simp [center, left, raw, mul_add, deriv_gen, h] <;> abel
  | inr r => by_cases h : r = q <;> simp [center, left, raw, mul_add, deriv_gen, h] <;> abel

theorem deriv_letter (p : n ⊕ n) (u : n → ℂ) (Y : Grass (n ⊕ n)) :
    deriv p (Y * letter u) =
      ((-Complex.I) * u (Sum.elim id id p)) • Y - deriv p Y * letter u := by
  simp only [letter, X, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, deriv_center,
    smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1
  rw [Finset.sum_eq_single (Sum.elim id id p)]
  · rw [if_pos rfl, mul_comm]
  · intro b _ h
    rw [if_neg (Ne.symm h), smul_zero]
  · simp

theorem deriv_product (p : n ⊕ n) (w : Rows n) :
    deriv p (product w) = (parity w * Complex.I) • erase (Sum.elim id id p) w := by
  induction w using List.reverseRecOn with
  | nil => simp [product, erase, Paper.deriv_one]
  | append_singleton l u ih =>
    have e : product [u] = letter u := by simp [product]
    have f : parity (l ++ [u]) = -parity l := by simp [parity, pow_succ]
    rw [product_append, e, deriv_letter, ih, smul_mul_assoc, f, erase_snoc,
      smul_add, smul_smul]
    rw [show (-parity l * Complex.I) * (parity l * u (Sum.elim id id p)) =
        -Complex.I * u (Sum.elim id id p) from by
          linear_combination (-Complex.I * u (Sum.elim id id p)) * parity_sq l]
    rw [neg_mul (parity l), neg_smul (parity l * Complex.I)]
    abel

end
end TargetThinGluino

#print axioms TargetThinGluino.deriv_center
#print axioms TargetThinGluino.deriv_letter
#print axioms TargetThinGluino.deriv_product
