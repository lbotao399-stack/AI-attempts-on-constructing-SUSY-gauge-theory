import D4Bridge.ScreenMotion
import D4Bridge.BlockRead

/-!
# Rapid decay in the difference of the two physical band indices
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)

/-- The same Schwartz seminorm for every scale and every pair of bands. -/
def price (N : ℕ) (f : SpaceTest) : ℝ :=
  6^N * (weightIntegral (volume : Measure Momentum) *
    blockTest volume ((1/2 : ℝ) • axis 0) N f)

theorem price_nonneg (N : ℕ) (f : SpaceTest) : 0 ≤ price N f := by
  unfold price
  exact mul_nonneg (by positivity) (mul_nonneg (weightIntegral_nonneg _) (apply_nonneg _ _))

theorem rapid_wave {E : ℝ} (hE : 0 < E) (j k N : ℕ) (Y : H →L[ℂ] H) (f : SpaceTest) :
    ‖∫ x, f x • windowWave S E j k Y x‖ ≤
      price N f * ‖Y‖ / (1+|(j:ℝ)-k|)^N := by
  have ht := unit_transfer volume f N (clock_unit S hE j) (clock_unit S hE k)
    (window_cont S hE j k Y) (window_bound S E j k Y) (window_derivative S hE j k Y)
  have hd : (1+|(j:ℝ)-k|)^N ≤ 2^N * (1+|(j:ℝ)/2-k/2|)^N := by
    rw [← mul_pow, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 2^N)).trans_eq ?_
  rw [price, show (6:ℝ) = 2*3 by norm_num, mul_pow]
  ring

#print axioms XuGap.NativeSchwartz.price
#print axioms XuGap.NativeSchwartz.price_nonneg
#print axioms XuGap.NativeSchwartz.rapid_wave
end XuGap.NativeSchwartz
