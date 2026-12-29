import XuGap.Sprint14AllRadii

/-! Spend an arbitrarily small part of the spacing exponent on all four
coordinate tests, uniformly over the integer radius. -/
namespace XuGap.Sprint14

noncomputable section

def logCost (ε : ℝ) : ℝ := 5 + 4 * (1 / (ε/4) / Real.log 2)

theorem logAllowance {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    axisCost n ^ 4 ≤ logCost ε ^ 4 * (2*(n : ℝ)) ^ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : 1 ≤ 2*(n : ℝ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  have hp : (2 : ℝ) ^ Nat.log 2 (2*n) ≤ 2*(n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2*n ≠ 0 by omega)
  have hh := (Real.log_le_log (by positivity) hp).trans
    (Real.log_le_rpow_div (by positivity) (show 0 < ε/4 by positivity))
  rw [Real.log_pow] at hh
  have hd := (le_div_iff₀ hlog).mpr hh
  have h1 := Real.one_le_rpow hn' (show 0 ≤ ε/4 by positivity)
  have haxis : axisCost n ≤ logCost ε * (2*(n : ℝ)) ^ (ε/4) := by
    unfold axisCost bits logCost
    push_cast
    rw [add_mul, mul_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
    linarith
  refine (pow_le_pow_left₀ (by unfold axisCost; positivity) haxis 4).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    show ε/4*((4 : ℕ) : ℝ) = ε by push_cast; ring]

def boxConstant (d C ε : ℝ) := 2*C * (1 + logCost ε ^ 4 * (2*d) ^ ε)

/-- One constant for every radius at fixed period. The input is the
ordinary two-row estimate with loss η on bounded deterministic weights;
the additional loss ε can be chosen independently. -/
theorem uniformSplit {n : ℕ} (hn : 0 < n) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a d η ε C : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hd : d = n*a)
    (hε : 0 < ε) (hC : 0 ≤ C) (ex direct : Site n → Site n → V)
    (he : Rows (fun x y => (a ^ (5 : ℝ)) • ex x y) (C * a ^ (4/5 - η)))
    (hf : Rows (fun x y => (a ^ (5 : ℝ)) • direct x y) (C * a ^ (4/5 - η)))
    (R : ℕ) :
    ‖inside (split a ex direct) R‖ ≤ boxConstant d C ε * a ^ (4/5 - η - ε) ∧
    ‖outside (split a ex direct) R‖ ≤ boxConstant d C ε * a ^ (4/5 - η - ε) := by
  have b := allSplitRadii ha ex direct he hf R
  have one : 1 ≤ a ^ (-ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ha ha' (neg_nonpos.mpr hε.le)
  have e : (2*(n : ℝ)) ^ ε = (2*d) ^ ε * a ^ (-ε) := by
    rw [hd, ← mul_assoc, Real.mul_rpow (by positivity) ha.le, mul_assoc,
      ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, mul_one]
  have vol := add_le_add one (logAllowance hn hε)
  rw [e] at vol
  have big : (1 + axisCost n ^ 4) * (2*C * a ^ (4/5 - η)) ≤
      boxConstant d C ε * a ^ (4/5 - η - ε) := by
    refine (mul_le_mul_of_nonneg_right vol (by positivity)).trans_eq ?_
    unfold boxConstant
    rw [sub_eq_add_neg (4/5 - η) ε, Real.rpow_add ha]
    ring
  exact ⟨b.1.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (by positivity)).trans big), b.2.trans big⟩

end

end XuGap.Sprint14

#print axioms XuGap.Sprint14.logAllowance
#print axioms XuGap.Sprint14.uniformSplit
