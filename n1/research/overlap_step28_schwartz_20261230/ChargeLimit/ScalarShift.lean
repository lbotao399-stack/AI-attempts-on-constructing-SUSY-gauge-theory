import ChargeLimit.ScalarHead

/-! Shifting a cutoff of the coefficient sum by an individual
monomial of a quadratic factor. Natural subtraction also handles degree zero. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

lemma low_shift (p : ℝ[X]) (x a : ℝ) (j q : ℕ) :
    low (C a * X^j * p) x q = (a*x^j) * low p x (q-j) := by
  induction q with
  | zero => simp [low_zero]
  | succ q ih =>
    rw [low_succ,ih,mul_assoc (C a),coeff_C_mul,coeff_X_pow_mul']
    by_cases h : j ≤ q
    · rw [if_pos h,show q+1-j = q-j+1 by omega,low_succ]
      have e : x^q = x^(q-j) * x^j := by rw [← pow_add,Nat.sub_add_cancel h]
      rw [e]
      ring
    rw [if_neg h,show q+1-j = q-j by omega,mul_zero,zero_mul,add_zero]

lemma band_shift (p : ℝ[X]) (x a : ℝ) (j q : ℕ) :
    band (C a * X^j * p) x q =
      (a*x^j) * (low p x (q+2-j) - low p x (q-j)) := by
  rw [band,low_shift,low_shift,mul_sub]

lemma Positive.mul (hp : Positive p) (hg : Positive g) : Positive (p*g) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hp _) (hg _)

lemma Positive.add (hp : Positive p) (hg : Positive g) : Positive (p+g) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (hp i) (hg i)

lemma mono_pos (ha : 0 ≤ x) (i : ℕ) : Positive (C x * X^i) := by
  intro j
  rw [coeff_C_mul_X_pow]
  split <;> first | exact ha | exact le_rfl

end ChargeLimit.ScalarMass
