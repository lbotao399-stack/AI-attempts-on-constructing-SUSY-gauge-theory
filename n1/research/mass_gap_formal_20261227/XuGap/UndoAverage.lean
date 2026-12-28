import XuGap.AverageOperator
import XuGap.SpatialError

/-!
# Removing the measurement average

An additive error of order rE suffices since the observable
has norm at most one. The estimate is taken between two finite
energy projections before the average is removed.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →L[ℂ] H} {E r : ℝ} (S : JointSpectrum H)

theorem JointSpectrum.sandwich_error (he : 0 ≤ E) (ha : ‖A‖ ≤ 1) (x : Momentum) :
    ‖compressed (S.cut E) (S.transport x A) - compressed (S.cut E) A‖ ≤ 8 * E * ‖x‖ := by
  have h₁ := S.bandWave_change he x 0
  have h₂ := S.bandWave_change he (-x) 0
  have h₀ : S.bandWave E 0 = S.cut E := by rw [JointSpectrum.bandWave,S.move_zero,one_mul]
  rw [sub_zero,h₀] at h₁
  rw [sub_zero,norm_neg,h₀] at h₂
  rw [← S.transport_cut,S.bandWave_transport,compressed]
  refine (sandwich_change h₁ h₂ (S.cut_band E).contraction (S.bandWave_norm E _)).trans ?_
  exact (mul_le_of_le_one_right (by positivity) ha).trans_eq (by ring)

theorem JointSpectrum.time_error (he : 0 ≤ E) (hr : 0 ≤ r) (ha : ‖A‖ ≤ 1)
    {t : ℝ} (ht : ‖t‖ ≤ 1/16) :
    ‖compressed (S.cut E) (S.timeOrbit r A t) - compressed (S.cut E) A‖ ≤ r*E := by
  refine (S.sandwich_error he ha ((t*r) • axis 0)).trans ?_
  rw [norm_smul,time_axis_norm,mul_one,norm_mul,Real.norm_of_nonneg hr]
  calc
    _ ≤ 8 * E * ((1/16)*r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hr) (by positivity)
    _ ≤ r*E := by nlinarith

variable [CompleteSpace H]

theorem JointSpectrum.undo_average (he : 0 ≤ E) (hr : 0 ≤ r) (ha : ‖A‖ ≤ 1)
    (f : ShortSeed (1/16)) :
    ‖compressed (S.cut E) (S.average r A f.f) - compressed (S.cut E) A‖ ≤ r*E := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let P := S.cut E
  let B := compressed P A
  let C (t : ℝ) := compressed P (S.timeOrbit r A t)
  have hi : Integrable (fun t => f.f t • C t v) := by
    have h := P.integrable_comp (S.average_int r A f.f (P v))
    simp only [Function.comp_def,map_smul] at h
    exact h
  have heq : (∫ t, f.f t • C t v) = compressed P (S.average r A f.f) v := by
    have h := P.integral_comp_comm (S.average_int r A f.f (P v))
    simp only [map_smul] at h
    exact h
  have h₀ : (∫ t, f.f t • B v) = B v := by rw [integral_smul_const,f.mass,one_smul]
  change ‖compressed P (S.average r A f.f) v - B v‖ ≤ _
  rw [← heq,← h₀,← integral_sub hi (f.f.integrable.smul_const _)]
  have hc : (∫ t, ‖f.f t‖ * (r*E*‖v‖)) = r*E*‖v‖ := by rw [integral_mul_const,f.norm,one_mul]
  refine (norm_integral_le_of_norm_le (f.f.integrable.norm.mul_const _) ?_).trans_eq hc
  filter_upwards with t
  by_cases hz : f.f t = 0
  · simp [hz]
  have ht := f.support (show t ∈ Function.support ⇑f.f from hz)
  rw [Metric.mem_closedBall,dist_zero_right] at ht
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left ((C t - B).le_of_opNorm_le (S.time_error he hr ha ht) v)
    (norm_nonneg _)

#print axioms XuGap.JointSpectrum.sandwich_error
#print axioms XuGap.JointSpectrum.time_error
#print axioms XuGap.JointSpectrum.undo_average

end XuGap
