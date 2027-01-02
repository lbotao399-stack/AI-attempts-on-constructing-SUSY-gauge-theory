import InteriorJets.Fee

/-! One common majorant for every degree up to the prescribed order. The connected price receives just the top moment. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ConnectedGas
theorem inflate {A R C T S B P : ℝ} {m N p : ℕ}
    (ha : 0 ≤ A) (hr : 0 ≤ R) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (hs : 0 ≤ S) (hp : 0 ≤ P) (hm : m ≤ N)
    (h : A * Real.exp S * ((R + (C+1)*(T+1)^(p+1))^N * P) ≤ B) :
    A * ((R+C*(T+1)^(p+1))^m * P) ≤ B := by
  refine le_trans ?_ h
  refine mul_le_mul (le_mul_of_one_le_right ha (Real.one_le_exp_iff.mpr hs))
    (mul_le_mul_of_nonneg_right ?_ hp) (by positivity) (by positivity)
  have ht' : 1 ≤ (T+1)^(p+1) := one_le_pow₀ (le_add_of_nonneg_left ht)
  have h₁ : 1 ≤ R + (C+1)*(T+1)^(p+1) :=
    le_add_of_nonneg_of_le hr (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hc) ht')
  exact (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)) R) m).trans (pow_le_pow_right₀ h₁ hm)

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.inflate
