-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelPriceBound
import OctoberMarkedTagLaw
import YM.RG.History

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {c f : Side} (S : StepData c f) {G : Gauge}

theorem noise_strict_pos (β : ℝ) (Q V : Config G c) : 0 < S.noise β Q V :=
  Finset.prod_pos fun _ _ => mul_pos (inv_pos.mpr (S.penaltyZ_pos β)) (Real.exp_pos _)

theorem recovered_density_positive (β : ℝ) (U : Config G f) (V : Config G c) :
    0 ≤ S.density β U V :=
  Finset.sum_nonneg fun t _ => mul_nonneg (S.likelihood_pos U t) (noise_strict_pos S _ _ _).le

/-- At fixed input the original joint tags do not depend on the outgoing field. -/
theorem density_continuous_out (β : ℝ) (U : Config G f) : Continuous (S.density β U) := by
  have term (t : S.Choices) : Continuous (fun V : Config G c =>
      S.likelihood U t * S.noise β (S.prediction U t) V) :=
    by
      have noise : Continuous (fun V : Config G c => S.noise β (S.prediction U t) V) := by
        unfold StepData.noise StepData.penaltyWeight
        fun_prop
      exact noise.const_mul (S.likelihood U t)
  exact continuous_finsetSum _ (fun t _ => term t)

theorem recovered_density_integrable (β : ℝ) (U : Config G f) :
    Integrable (S.density β U) (prior G c) := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (prior G c) := ⟨fun {_} _ => measure_lt_top _ _⟩
  exact (density_continuous_out S β U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Pointwise multiplicative comparison, with cost only on the bonds at which
    the outgoing prices can change.  No regularity of the incoming tags is used. -/
theorem density_output_le (β : ℝ) (U : Config G f) (V W : Config G c)
    (d : Edge (Site c) → ℝ)
    (hd : ∀ e (q : G.El), -β * S.kernel.penalty * G.price (V e * q⁻¹) ≤
      d e + -β * S.kernel.penalty * G.price (W e * q⁻¹)) :
    S.density β U V ≤ Real.exp (∑ e, d e) * S.density β U W := by
  have link (e : Edge (Site c)) (q : G.El) :
      (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V e * q⁻¹) ≤
        Real.exp (d e) * ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β (W e * q⁻¹)) := by
    have h := Real.exp_le_exp.mpr (hd e q)
    rw [Real.exp_add] at h
    unfold StepData.penaltyWeight
    calc
      _ ≤ (S.penaltyZ β G)⁻¹ * _ := mul_le_mul_of_nonneg_left h (inv_pos.mpr (S.penaltyZ_pos β)).le
      _ = _ := by ring
  have tagged (Q : Config G c) : S.noise β Q V ≤ Real.exp (∑ e, d e) * S.noise β Q W := by
    unfold StepData.noise
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => mul_nonneg (inv_pos.mpr (S.penaltyZ_pos β)).le (Real.exp_pos _).le)
      (fun e _ => link e (Q e))
  unfold StepData.density
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  calc
    _ ≤ S.likelihood U t * _ := mul_le_mul_of_nonneg_left (tagged (S.prediction U t)) (S.likelihood_pos U t)
    _ = _ := by ring

theorem recovered_step_kernel (h : S.patch.Branches S.kernel G) (β : ℝ) : S.IsKernel β G :=
  ⟨recovered_density_positive S β, S.density_meas h β, kernel_price_bound S h β,
    recovered_density_integrable S β, recovered_density_total S h β⟩

theorem recovered_transition_mass (s : Levels G) (m p : ℕ) (β : ℝ) :
    (s.clock.op m p).IsKernel β G :=
  recovered_step_kernel _ (s.blocks m p).branches β

#print axioms noise_strict_pos
#print axioms recovered_density_positive
#print axioms density_continuous_out
#print axioms recovered_density_integrable
#print axioms density_output_le
#print axioms recovered_step_kernel
#print axioms recovered_transition_mass
end OctoberRecovery
