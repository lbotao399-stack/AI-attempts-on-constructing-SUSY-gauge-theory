import XuGap.WilsonTests
import XuGap.GaugeGradient
import XuGap.FourTrials

/-!
# From the two nearest-neighbour residuals to four actual trials
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n] {U : BoxGauge n} {β : ℝ} (b : PairBoundary)
local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem PairBoundary.kernel_gap (hu : b.faceProduct β U ≠ 0)
    {t : ℝ} (ht : t ∈ spectrum ℝ (b.transport U).kernel) : 1/2 ≤ t^2 := by
  cases b
  · exact physical_kernel_gap (gaugeRegion_mem (β := β) hu) ht
  · exact magnetic_kernel_gap (magneticRegion_mem (β := β) hu) ht

theorem PairBoundary.smooth_test (hu : b.faceProduct β U ≠ 0)
    (v : SpinSpace (FullSlot n)) :
    let X := (b.transport U).negativeWilson
    2 * ‖opB (b.dirac U) v‖ ≤ 8*‖opB X v + v‖ + ‖opB (star X) v + v‖ := by
  have he := (b.transport U).test_residual v 0 (b.kernel_gap hu)
  dsimp only at he
  rw [b.half,sub_zero,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    sub_zero,add_zero,map_zero,add_zero,norm_zero,add_zero] at he
  exact he

theorem PairBoundary.wilson_trials (hu : b.faceProduct β U ≠ 0)
    {A : trialMap n} {s ε : ℝ} (hs : ∀ z, s * ‖z‖ ≤ ‖A z‖)
    (he : ∀ z, let X := (b.transport U).negativeWilson
      ‖opB X (A z) + A z‖ ≤ ε*‖z‖ ∧ ‖opB (star X) (A z) + A z‖ ≤ ε*‖z‖) :
    fourTrials (b.dirac U) A s (9/2*ε) := by
  refine ⟨hs,?_⟩
  intro z
  obtain ⟨ha,hb⟩ := he z
  have ht := b.smooth_test hu (A z)
  dsimp only at ht
  linarith only [ht,ha,hb]

end XuGap

#print axioms XuGap.PairBoundary.kernel_gap
#print axioms XuGap.PairBoundary.smooth_test
#print axioms XuGap.PairBoundary.wilson_trials
