import XuGap.WardResolventEndpoints

/-!
# A positive, uniform comparison at a single shifted level

Writing x = u/(a+u), the lower comparison uses the largest
coefficient allowed by the endpoint a = 0.
-/

noncomputable section
namespace XuGap.WardResolvent

variable (n : ℕ) {a u : ℝ}

def compensated (n : ℕ) (a u : ℝ) :=
  (a + u)^(n+1) * Real.exp (-(((n:ℝ)+1) * series n (u / (a+u))))

theorem fraction_unit (ha : 0 ≤ a) (hu : 0 < u) :
    u / (a+u) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left ha)⟩

theorem exchange (c : ℝ) (ha : 0 ≤ a) (hu : 0 < u) :
    test n c (u / (a+u)) * compensated n a u =
      a^(n+1) + c * u^(n+1) := by
  rw [test,compensated, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    mul_one,add_mul,mul_assoc c,← mul_pow,← mul_pow]
  have e : a + u ≠ 0 := by positivity
  rw [sub_mul,one_mul,div_mul_cancel₀ _ e, add_sub_cancel_right]

theorem pair_bounds (ha : 0 ≤ a) (hu : 0 < u) :
    a^(n+1) + shrink n ^ (2*(n+1)) * u^(n+1) ≤ compensated n a u ∧
    compensated n a u ≤ a^(n+1) + u^(n+1) := by
  have hs : 0 ≤ compensated n a u := by unfold compensated; positivity
  have h := fraction_unit ha hu
  constructor
  · rw [← exchange n _ ha hu]
    exact mul_le_of_le_one_left hs (test_upper n h)
  · have e := exchange n 1 ha hu
    rw [one_mul] at e
    exact (le_mul_of_one_le_left hs (test_lower n h)).trans_eq e

#print axioms XuGap.WardResolvent.compensated
#print axioms XuGap.WardResolvent.fraction_unit
#print axioms XuGap.WardResolvent.exchange
#print axioms XuGap.WardResolvent.pair_bounds

end XuGap.WardResolvent
