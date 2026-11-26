-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Block

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {c f : Side} (S : StepData c f) {G : Gauge}

/-- Product tests on the coarse links factor after the tagged prediction has been fixed. -/
theorem marked_noise_product (β : ℝ) (Q : Config G c)
    (F : Edge (Site c) → G.El → ℝ) :
    (∫ V, S.noise β Q V * (∏ e, F e (V e)) ∂prior G c) =
      ∏ e, ∫ u : G.El, ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β u) *
        F e (u * Q e) ∂G.probHaar := by
  have hlink (e : Edge (Site c)) :
      (∫ v : G.El, ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β (v * (Q e)⁻¹)) *
        F e v ∂G.probHaar) =
      ∫ u : G.El, ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β u) * F e (u * Q e) ∂G.probHaar := by
    have hr := (measurePreserving_mul_right G.probHaar (Q e)⁻¹).integral_comp
      ((Homeomorph.mulRight (Q e)⁻¹).measurableEmbedding)
      (fun u : G.El => ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β u) * F e (u * Q e))
    simpa [mul_assoc] using hr
  simp only [StepData.noise, ← Finset.prod_mul_distrib, prior]
  rw [integral_fintype_prod_eq_prod (fun e (v : G.El) =>
      ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β (v * (Q e)⁻¹)) * F e v)]
  exact Finset.prod_congr rfl (fun e _ => hlink e)

/-- The original noise normalizer is the constant test in the marked identity. -/
theorem recovered_noise_mass (β : ℝ) (Q : Config G c) :
    (∫ V, S.noise β Q V ∂prior G c) = 1 := by
  have h := marked_noise_product S β Q (fun _ _ => (1 : ℝ))
  have hZ : (S.penaltyZ β G)⁻¹ * (∫ u : G.El, S.penaltyWeight β u ∂G.probHaar) = 1 :=
    inv_mul_cancel₀ (S.penaltyZ_pos β).ne'
  simpa only [Finset.prod_const_one, mul_one, integral_const_mul, hZ] using h

/-- Integrable real coarse-link products retain the full finite mixture of predictions. -/
theorem marked_density_product (β : ℝ) (U : Config G f)
    (F : Edge (Site c) → G.El → ℝ)
    (hi : ∀ t : S.Choices, Integrable (fun V : Config G c =>
      S.noise β (S.prediction U t) V * ∏ e, F e (V e)) (prior G c)) :
    (∫ V, S.density β U V * (∏ e, F e (V e)) ∂prior G c) =
    ∑ t, S.likelihood U t * ∏ e, ∫ u : G.El,
      ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β u) *
        F e (u * S.prediction U t e) ∂G.probHaar := by
  simp only [StepData.density, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro t _
    rw [integral_const_mul, marked_noise_product]
    simp only [mul_assoc, integral_const_mul]
  · exact fun t _ => (hi t).const_mul _

theorem recovered_density_total (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) : (∫ V, S.density β U V ∂prior G c) = 1 := by
  have hi (t : S.Choices) : Integrable (fun V : Config G c =>
      S.noise β (S.prediction U t) V * ∏ _ : Edge (Site c), (1 : ℝ)) (prior G c) := by
    simpa using S.noise_integrable β (S.prediction U t)
  have hm := marked_density_product S β U (fun _ _ => (1 : ℝ)) hi
  have hZ : (S.penaltyZ β G)⁻¹ * (∫ u : G.El, S.penaltyWeight β u ∂G.probHaar) = 1 :=
    inv_mul_cancel₀ (S.penaltyZ_pos β).ne'
  simpa only [Finset.prod_const_one, mul_one, integral_const_mul, hZ, S.chosen h U] using hm

#print axioms marked_density_product
#print axioms recovered_density_total
#print axioms marked_noise_product
#print axioms recovered_noise_mass
end OctoberRecovery
