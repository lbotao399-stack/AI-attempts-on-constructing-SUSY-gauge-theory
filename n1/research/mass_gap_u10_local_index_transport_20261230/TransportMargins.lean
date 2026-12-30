import XuGap.TransportMark

/-! Concrete margins for the local Chern and all-center tests. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


theorem cubical_margin : (10:ℝ)/9 * 16 < 2 * Real.pi^2 := by
  nlinarith [Real.pi_gt_three]

theorem slope_margin : (3:ℝ)/10 < 3 / Real.pi^2 := by
  rw [lt_div_iff₀ (by positivity : 0 < Real.pi^2)]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

theorem probe_margin : (4:ℝ)+1/4 < (72/5)*(3/Real.pi^2) := by
  linarith only [slope_margin]

theorem thermal_price {x β : ℝ} (hx : 0 ≤ x) (hβ : (3/10)*x ≤ β)
    {c : Mark Ω} (hr : 0 ≤ c.rate)
    (hm : (72/5)*β ≤ c.rate * c.cap)
    (hi : Integrable (raw c) μ)
    (he : (∫ w, raw c w ∂μ) ≤ Real.exp (x/20)) :
    priced μ c ((4+1/4)*x) :=
  price_of_log hr hi he (by linarith only [hx,hβ,hm])

theorem square_price {x β : ℝ} (hx : 0 ≤ x) (hβ : (3/10)*x ≤ β)
    {c : Mark Ω} (hr : c.rate = (9/10)*β) (hc : c.cap = 16)
    (hi : Integrable (raw c) μ)
    (he : (∫ w, raw c w ∂μ) ≤ Real.exp (x/20)) :
    priced μ c ((4+1/4)*x) := by
  apply thermal_price hx hβ _ _ hi he
  · linarith
  · rw [hr, hc]; linarith

theorem linear_price {x β k : ℝ} (hx : 0 ≤ x) (hβ : (3/10)*x ≤ β)
    {c : Mark Ω} (hk : 0 < k) (hr : c.rate = k*β)
    (hc : 72/5 ≤ k*c.cap) (hi : Integrable (raw c) μ)
    (he : (∫ w, raw c w ∂μ) ≤ Real.exp (x/20)) :
    priced μ c ((4+1/4)*x) := by
  have hp : 0 ≤ β := by linarith
  apply thermal_price hx hβ _ _ hi he
  · rw [hr]; positivity
  · rw [hr]; linarith only [mul_le_mul_of_nonneg_right hc hp]

#print axioms XuGap.LocalIndex.cubical_margin
#print axioms XuGap.LocalIndex.slope_margin
#print axioms XuGap.LocalIndex.probe_margin
#print axioms XuGap.LocalIndex.thermal_price
#print axioms XuGap.LocalIndex.square_price
#print axioms XuGap.LocalIndex.linear_price

end XuGap.LocalIndex
end
