import XuGap.EnergyBlocks
import XuGap.TimeFrequency

/-!
# The first moment of a time regularization

The derivative of the block orbit costs one extra energy power.
Every input and output interval is retained.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

theorem unit_generator_bound {j : ℕ} {A : H →L[ℂ] H} (h : UnitInterval A j) :
    ‖A‖ ≤ 1+(j:ℝ) := by
  have hb : ‖(↑((j:ℝ) + 1/2) : ℂ) • (1 : H →L[ℂ] H)‖ ≤ (j:ℝ)+1/2 := by
    refine (norm_smul (↑((j:ℝ) + 1/2) : ℂ) (1 : H →L[ℂ] H)).trans_le ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1/2)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  unfold UnitInterval at h
  linarith [norm_sub_norm_le A ((↑((j:ℝ)+1/2) : ℂ) • (1 : H →L[ℂ] H))]

variable {m : ℕ} {C : ℝ} (T : TimeField E m C)

end XuGap
