import D4Bridge.RawBlocks

/-!
# Inverse-square control at each fixed input

The derivative order depends on growth alone. The cost of a fixed input
window may depend on its index, but is independent of the scale.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

def rate (C : ℝ) (p : ℕ) (f : SpaceTest) (k : ℕ) : ℝ :=
  price (p+2) f * C * (5+2*(k:ℝ))^p * (1+k)^2

private theorem weighted_bound (M C P j k : ℝ) (p : ℕ)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : M ≤ P * (C * (5+j+k)^p) / (1+|j-k|)^(p+2)) :
    (1+j)^2 * M ≤ P * C * (5+2*k)^p * (1+k)^2 := by
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1+j)^2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h1 : 1+j ≤ (1+k)*(1+|j-k|) := by
    nlinarith [le_abs_self (j-k), mul_nonneg hk (abs_nonneg (j-k))]
  have h2 : 5+j+k ≤ (5+2*k)*(1+|j-k|) := by
    nlinarith [le_abs_self (j-k), abs_nonneg (j-k), mul_nonneg hk (abs_nonneg (j-k))]
  have h3 : (1+j)^2 * (P * (C * (5+j+k)^p)) ≤
      ((1+k)*(1+|j-k|))^2 * (P * (C * ((5+2*k)*(1+|j-k|))^p)) := by
    gcongr
  refine h3.trans_eq ?_
  rw [mul_pow,mul_pow,pow_add]
  ring

include he hD in
theorem sample_rate [CompleteSpace H] (f : SpaceTest) (j k i : ℕ) :
    (1+(j:ℝ))^2 * ‖screen S (e i) j * sample S e D f (j+2) (k+2) i * screen S (e i) k‖ ≤
      rate C p f k := by
  have hc := (norm_nonneg _).trans (hD.2.2 0 0 i)
  simp only [Nat.cast_zero,add_zero,one_pow,mul_one] at hc
  rw [sample_window S e D he]
  apply weighted_bound _ C _ _ _ p (Nat.cast_nonneg _) (Nat.cast_nonneg _) (price_nonneg _ _) hc
  refine (rapid_wave S (he i) j k (p+2) _ f).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (price_nonneg _ _)) (by positivity)
  refine (hD.2.2 _ _ _).trans_eq ?_
  push_cast
  ring

theorem price_cont (p : ℕ) : Continuous (price p) :=
  continuous_const.mul (continuous_const.mul
    (blockTest_continuous volume ((1/2 : ℝ) • axis 0) p))

theorem price_zero (p : ℕ) : price p 0 = 0 := by
  rw [price,map_zero,mul_zero,mul_zero]

#print axioms XuGap.NativeSchwartz.rate
#print axioms XuGap.NativeSchwartz.sample_rate
#print axioms XuGap.NativeSchwartz.price_cont
#print axioms XuGap.NativeSchwartz.price_zero
end XuGap.NativeSchwartz
