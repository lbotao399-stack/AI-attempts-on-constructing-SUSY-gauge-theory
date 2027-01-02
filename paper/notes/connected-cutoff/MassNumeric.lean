import MinorLimit

/-! # Nonnegative mass coefficients and polynomial growth

A bound at one positive mass controls each coefficient. In the reverse
direction, taking one extra inverse power of the side gives a geometric
sum bounded by two, independently of the degree.
-/
namespace Paper.Occupied
variable {N b d D : ℕ} {m C : ℝ} {a : ℕ → ℝ}

theorem mass_coeff_of_sum (hm : 0 < m) (hinv : m⁻¹ ≤ (N:ℝ)^b)
    (ha : ∀ j, 0 ≤ a j) (hC : 0 ≤ C)
    (hs : (∑ j ∈ Finset.range (D+1), a j * m^j) ≤ C * (N:ℝ)^d * a 0) :
    ∀ j ≤ D, a j ≤ C * (N:ℝ)^(d+b*j) * a 0 := by
  intro j hj
  have ht : a j * m^j ≤ C * (N:ℝ)^d * a 0 :=
    (Finset.single_le_sum (f:=fun i => a i * m^i)
      (fun i _ => mul_nonneg (ha i) (pow_nonneg hm.le i))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hs
  calc
    a j = a j * m^j * (m⁻¹)^j := by
      rw [inv_pow, mul_inv_cancel_right₀ (pow_ne_zero j hm.ne')]
    _ ≤ C * (N:ℝ)^d * a 0 * ((N:ℝ)^b)^j :=
      mul_le_mul ht (pow_le_pow_left₀ (inv_nonneg.mpr hm.le) hinv j)
        (by positivity) (mul_nonneg (by positivity) (ha 0))
    _ = _ := by rw [pow_add,pow_mul]; ac_rfl

theorem mass_sum_of_coeff (hN : 2 ≤ N) (ha : 0 ≤ a 0) (hC : 0 ≤ C)
    (hc : ∀ j ≤ D, a j ≤ C * (N:ℝ)^(d+b*j) * a 0) :
    (∑ j ∈ Finset.range (D+1), a j * (((N:ℝ)^(b+1))⁻¹)^j) ≤
      (2*C) * (N:ℝ)^d * a 0 := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hhalf : (N:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := (inv_le_inv₀ hpos (by norm_num)).mpr hNr
  have hlt : (N:ℝ)⁻¹ < 1 := hhalf.trans_lt (by norm_num)
  have hg : (∑ j ∈ Finset.range (D+1), ((N:ℝ)⁻¹)^j) ≤ 2 := by
    rw [geom_sum_eq hlt.ne,div_le_iff_of_neg (sub_neg.mpr hlt)]
    linarith only [hhalf, pow_nonneg (inv_nonneg.mpr hpos.le) (D+1)]
  have hm : (N:ℝ)^b * ((N:ℝ)^(b+1))⁻¹ = (N:ℝ)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero b hpos.ne'), one_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (D+1), ((N:ℝ)⁻¹)^j * (C * (N:ℝ)^d * a 0) := by
      refine Finset.sum_le_sum fun j hj => ?_
      refine (mul_le_mul_of_nonneg_right (hc j (Nat.le_of_lt_succ
        (Finset.mem_range.mp hj))) (by positivity)).trans_eq ?_
      rw [pow_add,pow_mul,← hm,mul_pow]
      ring
    _ = (∑ j ∈ Finset.range (D+1), ((N:ℝ)⁻¹)^j) * (C * (N:ℝ)^d * a 0) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (C * (N:ℝ)^d * a 0) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by ac_rfl

end Paper.Occupied
