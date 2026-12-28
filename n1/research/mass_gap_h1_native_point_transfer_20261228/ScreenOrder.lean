import D4Bridge.RectangleTime

/-! A single directional derivative pays for one power of the difference
between the window indices. The estimate also covers touching windows. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)

def masked (f : SpaceTest) (j k i : ℕ) : H →L[ℂ] H :=
  screen S (e i) j * sample S e D f (j+2) (k+2) i * screen S (e i) k

include he in
theorem masked_step (f : SpaceTest) (j k i : ℕ) :
    (1+|(j:ℝ)-k|) * ‖masked S e D f j k i‖ ≤
      3 * ‖masked S e D f j k i‖ + 2 *
        ‖masked S e D (SchwartzMap.pderivCLM ℂ ((1/2:ℝ) • axis 0) f) j k i‖ := by
  let Y := D (j+2) (k+2) i
  have h := unit_separation (clock_unit S (he i) j) (clock_unit S (he i) k)
    (masked S e D f j k i)
  have u := schwartz_ibp volume f (timeAction 1 (clock S (e i) j) (clock S (e i) k))
    (window_cont S (he i) j k Y) (window_bound S (e i) j k Y)
    (window_derivative S (he i) j k Y)
  unfold masked at h ⊢
  rw [sample_window S e D he,u,norm_neg,← sub_div,abs_div,abs_of_pos (by norm_num :
    (0:ℝ) < 2)] at h
  rw [sample_window S e D he,sample_window S e D he]
  unfold Y at h
  linarith

#print axioms XuGap.NativeSchwartz.masked
#print axioms XuGap.NativeSchwartz.masked_step
end XuGap.NativeSchwartz
