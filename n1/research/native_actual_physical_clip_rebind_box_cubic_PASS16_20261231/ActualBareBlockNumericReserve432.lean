import Mathlib.Tactic

/-! Exact scalar reserve for the literal grouped Wilson block
k_B=32768, rho=511/512. The only moderately large rational check
is exponent 512, not exponent 32768. No native_decide. Source-only. -/
namespace Step17Source.Occupied.HardTwo

theorem actualBareBlockLiteralReserve432 :
    8*12*(131073:ℝ)^4*(511/512:ℝ)^32768 < 1/256 := by
  have h32 : (511/512:ℝ)^32 ≤ 47/50 := by norm_num
  have h16 : (47/50:ℝ)^16 ≤ 3/8 := by norm_num
  have h512 : (511/512:ℝ)^512 ≤ 3/8 := calc
    _ = ((511/512:ℝ)^32)^16 := by rw [←pow_mul]
    _ ≤ (47/50:ℝ)^16 := by gcongr
    _ ≤ _ := h16
  have h8 : (3/8:ℝ)^8 ≤ 1/2048 := by norm_num
  have h64 : (511/512:ℝ)^32768 ≤ (1/2048:ℝ)^8 := by
    calc
      _ = ((511/512:ℝ)^512)^64 := by rw [←pow_mul]
      _ ≤ (3/8:ℝ)^64 := by gcongr
      _ = ((3/8:ℝ)^8)^8 := by rw [←pow_mul]
      _ ≤ (1/2048:ℝ)^8 := by gcongr
  calc
    _ ≤ 8*12*(131073:ℝ)^4*(1/2048:ℝ)^8 :=
      mul_le_mul_of_nonneg_left h64 (by positivity)
    _ < 1/256 := by norm_num

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualBareBlockLiteralReserve432
