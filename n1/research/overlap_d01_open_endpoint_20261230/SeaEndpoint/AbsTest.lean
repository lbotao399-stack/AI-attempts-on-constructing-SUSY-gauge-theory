import SeaEndpoint.Stein

/-! The function x/(1+|x|) has a continuous derivative, including at the origin. Its integration by parts term is exactly 2|x| minus one. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor

def trial (x : ℝ) := x / (1 + |x|)

def slopeTrial (x : ℝ) := 1 / (1 + |x|) ^ 2

theorem slope_cont : Continuous slopeTrial :=
  continuous_const.div ((continuous_const.add continuous_id.abs).pow 2)
    (fun x => pow_ne_zero _ (by change (1:ℝ) + |x| ≠ 0; positivity))

theorem trial_origin : HasDerivAt trial (slopeTrial 0) 0 := by
  have c : Continuous (fun x : ℝ => 1 / (1 + |x|)) :=
    continuous_const.div (continuous_const.add continuous_id.abs) fun x => by
      change (1:ℝ) + |x| ≠ 0
      positivity
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h : Tendsto (fun x : ℝ => 1 / (1 + |x|)) (𝓝[≠] 0) (𝓝 (slopeTrial 0)) := by
    have h₀ := c.tendsto (0:ℝ)
    simp only [abs_zero,add_zero,div_one] at h₀
    simpa [slopeTrial] using h₀.mono_left (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn : x ≠ 0 := hx
  simp only [trial,zero_add,zero_div,sub_zero,smul_eq_mul,← mul_div_assoc,inv_mul_cancel₀ hn]

theorem trial_deriv (x : ℝ) : HasDerivAt trial (slopeTrial x) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · have m := (hasDerivAt_id' x).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
      (by dsimp; linarith)
    have e : HasDerivAt (fun t : ℝ => t / (1 - t)) (slopeTrial x) x := by
      convert m using 1
      simp [slopeTrial,abs_of_neg h,sub_eq_add_neg]
    apply e.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [trial,abs_of_neg ht,sub_eq_add_neg]
  · exact h.symm ▸ trial_origin
  · have m := (hasDerivAt_id' x).div ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id' x))
      (by dsimp; linarith)
    have e : HasDerivAt (fun t : ℝ => t / (1 + t)) (slopeTrial x) x := by
      convert m using 1
      simp [slopeTrial,abs_of_pos h]
    apply e.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [trial,abs_of_pos ht]

theorem trial_eval (x : ℝ) : stein trial slopeTrial x = 2 * |x| - 1 := by
  unfold stein trial slopeTrial
  have e : 0 < 1 + |x| := by positivity
  field_simp
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h]
    ring
  · rw [abs_of_nonneg h]
    ring

#print axioms XuGap.SeaEndpoint.trial
#print axioms XuGap.SeaEndpoint.slopeTrial
#print axioms XuGap.SeaEndpoint.slope_cont
#print axioms XuGap.SeaEndpoint.trial_origin
#print axioms XuGap.SeaEndpoint.trial_deriv
#print axioms XuGap.SeaEndpoint.trial_eval

end XuGap.SeaEndpoint
