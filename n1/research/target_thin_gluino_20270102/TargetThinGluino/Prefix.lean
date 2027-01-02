import TargetThinGluino.Slice

/-! Differentiating a centered product after an arbitrary exterior prefix. The prefix has no parity or degree restriction. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem deriv_prefix (p : n ⊕ n) (Y : Grass (n ⊕ n)) (w : Rows n) :
    deriv p (Y * product w) =
      Y * deriv p (product w) + parity w • (deriv p Y * product w) := by
  induction w using List.reverseRecOn with
  | nil => simp [product, parity, Paper.deriv_one]
  | append_singleton l u ih =>
    have e : product [u] = letter u := by simp [product]
    have f : parity (l ++ [u]) = -parity l := by simp [parity, pow_succ]
    rw [product_append, e, ← mul_assoc, deriv_letter, deriv_letter, ih,
      add_mul, smul_mul_assoc, mul_assoc, mul_assoc, mul_sub, mul_smul_comm, f,
      neg_smul]
    abel

end
end TargetThinGluino

#print axioms TargetThinGluino.deriv_prefix
