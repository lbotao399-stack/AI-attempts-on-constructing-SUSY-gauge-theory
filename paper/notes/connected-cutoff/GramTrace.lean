import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Smooth trace coordinates near the identity trace 2. -/
namespace Paper.ConnectedCutoff
open Filter
open scoped ContDiff Topology

theorem gram_trace_extension {f h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (he : ∀ t : ℝ, h (t^2) = f (2 * ((1 - t^2)/(1 + t^2)))) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝[≤] (2 : ℝ)] f := by
  have hp (z : ℝ) : 0 < 2 + z * Real.smoothTransition z := by
    apply add_pos_of_pos_of_nonneg zero_lt_two
    rcases le_total 0 z with hz | hz
    · exact mul_nonneg hz (Real.smoothTransition.nonneg z)
    · rw [Real.smoothTransition.zero_of_nonpos hz,mul_zero]
  refine ⟨fun z => h ((2-z)/(2+z*Real.smoothTransition z)), ?_, ?_⟩
  · exact hh.comp ((contDiff_const.sub contDiff_id).div
      (contDiff_const.add (contDiff_id.mul Real.smoothTransition.contDiff))
      fun z => (hp z).ne')
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (one_lt_two : (1:ℝ) < 2)),
    self_mem_nhdsWithin] with z hz hz'
  change 1 ≤ z at hz
  change z ≤ 2 at hz'
  have hpz : 0 < 2 + z := add_pos zero_lt_two (zero_lt_one.trans_le hz)
  have hr := div_nonneg (sub_nonneg.mpr hz') hpz.le
  have ht := he (Real.sqrt ((2-z)/(2+z)))
  rw [Real.sq_sqrt hr] at ht
  rw [Real.smoothTransition.one_of_one_le hz,mul_one,ht]
  apply congrArg f
  rw [← mul_div_assoc,div_eq_iff (add_pos_of_pos_of_nonneg zero_lt_one hr).ne']
  field_simp
  ring

end Paper.ConnectedCutoff
