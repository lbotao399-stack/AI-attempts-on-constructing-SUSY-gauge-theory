import ChargeLimit.ScalarFactor

/-! The singular-value factor for an additive mass. Interior factors
are irreducible over the reals. Repeated real roots are allowed at the endpoints. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

def quad (x : ℝ) : ℝ[X] := X^2 + C (2*x)*X + C x

lemma quad_eval (x y : ℝ) : (quad x).eval y = y^2 + 2*x*y + x := by
  simp [quad]

lemma quad_degree (x : ℝ) : (quad x).natDegree = 2 := by
  simpa only [quad,map_one,one_mul] using
    (natDegree_quadratic (b:=2*x) (c:=x) (one_ne_zero : (1:ℝ) ≠ 0))

lemma quad_pos (hx : 0 ≤ x) : Positive (quad x) := by
  simpa only [quad,pow_one,pow_zero,map_one,mul_one,one_mul] using
    (((mono_pos (zero_le_one : (0:ℝ) ≤ 1) 2).add (mono_pos (mul_nonneg (by norm_num) hx) 1)).add
      (mono_pos hx 0))

theorem line (hx : 0 ≤ x) : Extend (X + C x) := by
  apply Extend.prime (irreducible_of_degree_eq_one (degree_X_add_C x)).prime
  · simpa only [pow_one,pow_zero,map_one,one_mul,mul_one] using
      (mono_pos (zero_le_one : (0:ℝ) ≤ 1) 1).add (mono_pos hx 0)
  · rw [natDegree_X_add_C]
    decide
  simp only [eval_add,eval_X,eval_C]
  positivity

theorem inner (hx : 0 < x) (hy : x < 1) : Extend (quad x) := by
  have hi : Irreducible (quad x) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [quad_degree]
      decide
    intro z
    rw [IsRoot,quad_eval]
    apply ne_of_gt
    nlinarith [sq_nonneg (z+x),mul_pos hx (sub_pos.mpr hy)]
  apply Extend.prime hi.prime (quad_pos hx.le) (quad_degree x).le
  rw [quad_eval]
  positivity

theorem quadratic (hx : 0 ≤ x) : Extend (quad x) := by
  by_cases ht : x^2 < x
  · exact inner (lt_of_le_of_lt (sq_nonneg x) ht) (by nlinarith)
  let d := Real.sqrt (x^2-x)
  have he : d^2 = x^2-x := Real.sq_sqrt (sub_nonneg.mpr (le_of_not_gt ht))
  have hd : d ≤ x := le_of_sq_le_sq (by rw [he]; linarith) hx
  have hf : quad x = (X+C (x+d))*(X+C (x-d)) := by
    have e : x*x-d^2=x := by nlinarith only [he]
    unfold quad
    rw [map_add,map_sub,map_mul,map_ofNat]
    have h := congrArg (C : ℝ →+* ℝ[X]) e
    rw [map_sub,map_mul,map_pow] at h
    linear_combination -h
  rw [hf]
  exact (line (add_nonneg hx (Real.sqrt_nonneg _))).mul (line (sub_nonneg.mpr hd))

end ChargeLimit.ScalarMass
