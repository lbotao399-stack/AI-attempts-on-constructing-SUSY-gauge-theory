import XuGap.WardMassOrderSingle

/-!
# One clipped expectation controls microscopic affinity
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem clip_power (hs : small v h) :
    capped r v h ^ 8 ≤ common r v h / partition r v := by
  have hd := part_pos r hs.1
  refine (pow_le_pow_left₀ (clip_nn r hs) (cap_le r hs) 8).trans ?_
  rw [div_pow,div_le_div_iff₀ (by positivity) hd]
  refine (mul_le_mul_of_nonneg_right (interpolated r hs) hd.le).trans_eq ?_
  ring

theorem one_affinity (hs : small v h) :
    curvature r v h * capped r v h ^ 16 ≤ affinity r v h ^ 2 := by
  have hp := pair_pos r hs
  have hz := part_pos r hs.1
  have hu := pow_le_pow_left₀ (by positivity) (clip_power r hs) 2
  rw [← pow_mul,div_pow,le_div_iff₀ (by positivity),mul_comm] at hu
  rw [curvature,affinity,div_pow,Real.sq_sqrt hp.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hu hp.le

theorem cap_to_order (hs : small v h) :
    curvature r v h ^ 2 * capped r v h ^ 32 ≤ 4 * reversal r v h 0 := by
  have hq := (curve_pos r hs).le
  have hb := pow_le_pow_left₀ (by positivity) (one_affinity r hs) 2
  rw [mul_pow,← pow_mul,← pow_mul] at hb
  have ha : affinity r v h ^ 4 ≤ 4 * reversal r v h 0 := by
    linarith only [affinity_lower r hs (le_refl 0)]
  exact hb.trans ha

#print axioms XuGap.WardMassOrder.clip_power
#print axioms XuGap.WardMassOrder.one_affinity
#print axioms XuGap.WardMassOrder.cap_to_order

end XuGap.WardMassOrder
