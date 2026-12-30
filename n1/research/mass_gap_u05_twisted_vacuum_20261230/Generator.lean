import TwistedVacuum.Powers

/-! Identification of the limiting power with the norm-convergent operator exponential. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A] [CompleteSpace A]


def exactStep (B : A) (n : ℕ) : A := NormedSpace.exp ℝ ((n : ℝ)⁻¹ • B)

omit [NormOneClass A] in
theorem step_limit (B : A) : Tendsto (speed (exactStep B)) atTop (𝓝 B) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_ne_zero (by positivity)
  have e := (hasDerivAt_exp_smul_const B (0 : ℝ)).tendsto_slope_zero.comp h
  simpa only [speed,exactStep,Function.comp_def,inv_inv,zero_add,zero_smul,
    NormedSpace.exp_zero,one_mul] using e

omit [NormOneClass A] in
theorem exact_power (B : A) {n : ℕ} (hn : 0 < n) : exactStep B n ^ n = NormedSpace.exp ℝ B := by
  unfold exactStep
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by positivity),one_smul]

theorem generated {P : ℕ → A} {B : A} (h : Tendsto (speed P) atTop (𝓝 B)) :
    Tendsto (fun n => P n ^ n) atTop (𝓝 (NormedSpace.exp ℝ B)) := by
  have e : Tendsto (fun n => exactStep B n ^ n) atTop (𝓝 (NormedSpace.exp ℝ B)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (exact_power _ hn).symm
  simpa only [zero_add,sub_add_cancel] using (same_powers h (step_limit B)).add e

#print axioms TwistedVacuum.exactStep
#print axioms TwistedVacuum.step_limit
#print axioms TwistedVacuum.exact_power
#print axioms TwistedVacuum.generated

end TwistedVacuum
end
