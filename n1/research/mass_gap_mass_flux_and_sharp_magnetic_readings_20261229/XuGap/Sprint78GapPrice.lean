import XuGap.Sprint78DiagonalRead

/-!
# A dimensionless price for the actual occupied graph
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable {σ g : ℝ}

theorem rescaled_price {x : ℝ} (hx : 0 < x)
    (price : g^2 * (1 + 36*t^2 - 36*g^2) ≤ σ^2) :
    (g/x)^2 * ((1/(6*x))^2 + (t/x)^2 - (g/x)^2) ≤ (1/(6*x))^2 * (σ/x)^2 := by
  calc
    _ = g^2 * (1 + 36*t^2 - 36*g^2) / (36*x^4) := by ring
    _ ≤ σ^2 / (36*x^4) := div_le_div_of_nonneg_right price (by positivity)
    _ = _ := by ring

theorem priced_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {P F W : Submodule ℂ E} {x : ℝ}
    (hn : 1 ≤ x) (minus : W ≤ Pᗮ)
    (high : ∀ w ∈ Wᗮ ⊓ Pᗮ, ‖w‖ ≤ 6*x*‖pr Fᗮ w‖)
    (low : ∀ b ∈ W, x * ‖pr Fᗮ b‖ ≤ t * ‖b‖)
    (read : ∀ b ∈ W, σ * ‖b‖ ≤ x * ‖pr (receiver P F W) (pr F b)‖)
    (hg : 0 < g) (lt : g < 1/6) (hs : 0 ≤ σ)
    (price : g^2 * (1 + 36*t^2 - 36*g^2) ≤ σ^2) :
    ∀ w ∈ Pᗮ, g/x * ‖w‖ ≤ ‖pr Fᗮ w‖ := by
  have hx : 0 < x := by linarith
  have hc : 0 < 1/(6*x) := by positivity
  have cap : 1/(6*x) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine response_opposite_gap minus hc cap ?_ ?_ ?_ (by positivity) ?_ (by positivity)
    (rescaled_price hx price)
  · intro w hw
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact high w hw
  · intro b hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hx, mul_comm]
    exact low b hb
  · intro b hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hx, mul_comm _ x]
    exact read b hb
  · rw [show 1/(6*x) = (1/6)/x by ring]
    exact (div_lt_div_iff_of_pos_right hx).mpr lt

/-- The frozen common Gram delay and the original response error. -/
def coefficient : ℝ := Real.sqrt (11/24) - 3/64

theorem coefficient_range : 63/100 < coefficient ∧ coefficient < 2/3 := by
  unfold coefficient
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11/24)
  have b := Real.sqrt_nonneg (11/24)
  constructor <;> nlinarith

theorem shift_price (he : 0 < ε) (ht : 0 ≤ t) (cap : t ≤ 1/1024)
    (small : 12*(ε+32*t)*t ≤ ε) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (a*ε)^2 * (1 + 36*t^2 - 36*(a*ε)^2) ≤
      ((a+1/64)*ε - 6*t^2)^2 ∧ 0 ≤ (a+1/64)*ε - 6*t^2 := by
  have e : 18*a*t^2 ≤ 3/16*t := by
    linarith only [mul_le_mul_of_nonneg_right cap ht,
      mul_le_mul_of_nonneg_right ha1 (sq_nonneg t), ht]
  have h : a*ε * (1+18*t^2) ≤ (a+1/64)*ε - 6*t^2 := by
    linarith only [small, mul_le_mul_of_nonneg_right e he.le]
  have u : 1 + 36*t^2 - 36*(a*ε)^2 ≤ (1+18*t^2)^2 := by
    linarith only [sq_nonneg (a*ε), sq_nonneg (t^2)]
  refine ⟨?_, le_trans (by positivity) h⟩
  exact (mul_le_mul_of_nonneg_left u (sq_nonneg (a*ε))).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h 2)

theorem frozen_weight {r : ℝ} (hr : 11/12 ≤ r^2) (rp : 0 ≤ r) :
    Real.sqrt (11/24) ≤ Real.sqrt 2 / 2 * r := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by norm_num), mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
  linarith

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.rescaled_price
#print axioms XuGap.Sprint78.priced_gap
#print axioms XuGap.Sprint78.coefficient
#print axioms XuGap.Sprint78.coefficient_range
#print axioms XuGap.Sprint78.shift_price
#print axioms XuGap.Sprint78.frozen_weight
