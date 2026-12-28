import D4Bridge.SquareOrder

/-! Order one for the physical squares implies order one on every pair
of scaled windows, with arbitrary decay in their separation. -/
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
    {C : ℝ} {p : ℕ} (hD : Raw S e D C p)
    (U : Ultrafilter ℕ)

include he hD in
theorem masked_rapid (h : SquareOrder S e D U) (N : ℕ) (f : SpaceTest) (hf : LocalTest 1 f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j k : ℕ, ∀ᶠ i in (U : Filter ℕ),
      (1+|(j:ℝ)-k|)^N * ‖masked S e D f j k i‖ ≤ A*(1+(j:ℝ)+k) := by
  induction N generalizing f with
  | zero =>
    simpa only [pow_zero,one_mul] using masked_linear S e D he hD U h f hf
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih f hf
    obtain ⟨B,hB,hb⟩ := ih _ (test_local hf ((1/2:ℝ) • axis 0))
    refine ⟨3*A+2*B,by positivity,fun j k => ?_⟩
    filter_upwards [ha j k,hb j k] with i hx hy
    rw [pow_succ,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (masked_step S e D he f j k i) (by positivity)).trans ?_
    linarith only [hx,hy]

include he hD in
theorem linear_windows (h : SquareOrder S e D U) (f : SpaceTest) (hf : LocalTest 1 f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j k : ℕ, ∀ᶠ i in (U : Filter ℕ),
      ‖nativeWindowData S e (blocks S e D he hD f) j k i‖ ≤
        A*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3 := by
  obtain ⟨A,hA,ha⟩ := masked_rapid S e D he hD U h 3 f hf
  refine ⟨A,hA,fun j k => ?_⟩
  filter_upwards [ha j k] with i hi
  rw [native_screen,le_div_iff₀ (by positivity),mul_comm]
  exact hi

#print axioms XuGap.NativeSchwartz.masked_rapid
#print axioms XuGap.NativeSchwartz.linear_windows
end XuGap.NativeSchwartz
