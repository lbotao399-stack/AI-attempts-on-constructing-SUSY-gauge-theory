import TwistedVacuum.Speed

/-! The same infinitesimal increment gives asymptotically equal powers. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
variable {A : Type} [NormedRing A] [NormOneClass A]
variable [NormedAlgebra ℝ A]


theorem bounded_power {P Q : ℕ → A} {B : A} (hP : Tendsto (speed P) atTop (𝓝 B))
    (hQ : Tendsto (speed Q) atTop (𝓝 B)) :
    ∀ᶠ n in atTop, ‖P n ^ n - Q n ^ n‖ ≤ Real.exp (‖B‖ + 1) * ‖speed P n - speed Q n‖ := by
  filter_upwards [eventual_bound hP, eventual_bound hQ, eventually_gt_atTop (0 : ℕ)]
    with n hp hq hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : 1 ≤ Real.exp ((‖B‖ + 1) / (n : ℝ)) := Real.one_le_exp (by positivity)
  have h := power_bound hb hp hq n
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn'.ne'] at h
  unfold speed
  rw [← smul_sub, sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hn'.le, ← mul_assoc]
  exact h

theorem same_powers {P Q : ℕ → A} {B : A} (hP : Tendsto (speed P) atTop (𝓝 B))
    (hQ : Tendsto (speed Q) atTop (𝓝 B)) :
    Tendsto (fun n => P n ^ n - Q n ^ n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (hP.sub hQ).norm.const_mul (Real.exp (‖B‖ + 1))
  rw [sub_self,norm_zero,mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds h (Eventually.of_forall fun _ => norm_nonneg _) (bounded_power hP hQ)

#print axioms TwistedVacuum.bounded_power
#print axioms TwistedVacuum.same_powers

end TwistedVacuum
end
