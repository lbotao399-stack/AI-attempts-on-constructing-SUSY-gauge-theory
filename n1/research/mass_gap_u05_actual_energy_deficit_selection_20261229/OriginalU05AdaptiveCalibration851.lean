import XuGap.OriginalU05ActualDeficitRatio851
namespace XuGap
theorem originalU05AdaptiveCalibration851
    (R C₀ threshold C c a m ν H M A η : ℝ)
    (hR : 1 < R) (hC₀ : 0 ≤ C₀) (ht : 0 < threshold)
    (hC : 0 ≤ C) (hc : 0 < c) (ha : 0 < a) (hν : 0 ≤ ν)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hA : 0 ≤ A) (hη : (ν+1)*A ≤ η)
    (q0 : ℕ) (ε : ℕ → ℝ) (hε : ∀ q ≥ q0, ε q ≤ threshold/2)
    (hm : |m| ≤ C*Real.exp ((H+M+1)*A))
    (hcal : ∀ q : ℕ, q0 ≤ q → ε q + C₀ * Real.exp ((H+M+1)*A) / R^q ≤ threshold →
      c / (R^q)^ν ≤ a) :
    |-m/a| ≤ (C/c)*(R^q0+R*(2*C₀/threshold))^ν * Real.exp ((M+1)*η) * Real.exp (H*η) := by
  have hT : 0 ≤ 2*C₀/threshold := div_nonneg (by linarith) ht.le
  refine originalU05ActualDeficitRatio851 R (2*C₀/threshold) C c a m ν H M A η hR hT hC hc ha hν hH hM hA hη q0 hm ?_
  intro q hq0 hq
  apply hcal q hq0
  have hp : 0 < R^q := pow_pos (by linarith) _
  have hh : C₀ * Real.exp ((H+M+1)*A) / R^q ≤ threshold/2 := by
    apply (div_le_iff₀ hp).2
    rw [div_mul_eq_mul_div] at hq
    have hb := (div_le_iff₀ ht).1 hq
    linarith
  linarith [hε q hq0]
#print axioms originalU05AdaptiveCalibration851
end XuGap
