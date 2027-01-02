import AxialCopies.Radius

/-! Pass from the row norm to the physical two-norm once in the fixed two-dimensional fundamental representation. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]

open scoped Matrix.Norms.Operator

theorem norm_conversion : ∃ c : ℝ, 0 ≤ c ∧ ∀ M : Mat2, norm₂ M ≤ c*‖M‖ := by
  obtain ⟨c,b⟩ := (isCompact_closedBall (0:Mat2) 1).exists_bound_of_continuousOn
    norm₂_cont.continuousOn
  have a := b 0 (by simp)
  have hc := (norm_nonneg _).trans a
  refine ⟨c,hc,fun M => ?_⟩
  by_cases e : M = 0
  · subst M
    have w := norm₂_scale 0 (0:Mat2)
    simpa only [zero_smul,abs_zero,zero_mul,norm_zero,mul_zero] using w.le
  have d := norm_pos_iff.mpr e
  have k := b (‖M‖⁻¹ • M) (by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_of_pos d,inv_mul_cancel₀ d.ne'])
  rw [Real.norm_eq_abs,norm₂_scale,abs_inv,abs_of_pos d] at k
  have t := norm₂_nn M
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr d.le) t),inv_mul_eq_div,div_le_iff₀ d] at k
  exact k

def conversion := norm_conversion.choose

theorem conversion_nn : 0 ≤ conversion := norm_conversion.choose_spec.1
theorem convert_norm (M : Mat2) : norm₂ M ≤ conversion*‖M‖ := norm_conversion.choose_spec.2 M

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.norm_conversion
#print axioms XuGap.AxialCopies.conversion
#print axioms XuGap.AxialCopies.conversion_nn
#print axioms XuGap.AxialCopies.convert_norm
