import TargetThinGluino.Letter

/-! Finite ordered rows with arbitrary complex coefficients at fixed links. Left deletion preserves every other slot. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

abbrev Rows (n : Type*) := List (n → ℂ)

def letter (u : n → ℂ) : Grass (n ⊕ n) := ∑ j, u j • X j

def product (w : Rows n) : Grass (n ⊕ n) := (w.map letter).prod

def parity (w : Rows n) : ℂ := (-1 : ℂ)^w.length

def erase (r : n) : Rows n → Grass (n ⊕ n)
  | [] => 0
  | u :: w => u r • product w - letter u * erase r w

theorem product_append (l k : Rows n) :
    product (l ++ k) = product l * product k := by simp [product]

omit [DecidableEq n] [Fintype n] in
theorem parity_append (l k : Rows n) : parity (l ++ k) = parity l * parity k := by
  simp [parity, pow_add]

omit [DecidableEq n] [Fintype n] in
theorem parity_sq (l : Rows n) : parity l * parity l = 1 := by
  rw [parity, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem erase_append (r : n) (l k : Rows n) :
    erase r (l ++ k) = erase r l * product k + parity l • (product l * erase r k) := by
  induction l with
  | nil => simp [erase, product, parity]
  | cons u l ih =>
    rw [List.cons_append, erase, product_append, ih, erase, sub_mul, smul_mul_assoc,
      mul_add, mul_smul_comm, mul_assoc]
    have f : parity (u :: l) = -parity l := by simp [parity, pow_succ]
    have e : product (u :: l) = letter u * product l := by simp [product]
    rw [f, e, neg_smul, mul_assoc]
    abel

theorem erase_snoc (r : n) (l : Rows n) (u : n → ℂ) :
    erase r (l ++ [u]) = erase r l * letter u + (parity l * u r) • product l := by
  rw [erase_append, erase, erase, mul_zero, sub_zero, mul_smul_comm, smul_smul]
  simp [product]

end
end TargetThinGluino

#print axioms TargetThinGluino.Rows
#print axioms TargetThinGluino.letter
#print axioms TargetThinGluino.product
#print axioms TargetThinGluino.parity
#print axioms TargetThinGluino.erase
#print axioms TargetThinGluino.product_append
#print axioms TargetThinGluino.parity_append
#print axioms TargetThinGluino.parity_sq
#print axioms TargetThinGluino.erase_append
#print axioms TargetThinGluino.erase_snoc
