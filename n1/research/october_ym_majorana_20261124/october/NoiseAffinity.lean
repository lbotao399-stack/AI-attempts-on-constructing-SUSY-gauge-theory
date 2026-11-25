-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Block

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open MeasureTheory Lattice Wilson RG
open scoped BigOperators

variable {c f : Side} (S : StepData c f) {G : Gauge}

/-- Square roots of the two translated densities use the original midpoint noise. -/
theorem midpoint_link_density (β γ : ℝ) (v : G.El) :
    Real.sqrt (((S.penaltyZ β G)⁻¹ * S.penaltyWeight β v) *
      ((S.penaltyZ γ G)⁻¹ * S.penaltyWeight γ v)) =
      (Real.sqrt (S.penaltyZ β G * S.penaltyZ γ G))⁻¹ *
        S.penaltyWeight ((β + γ) / 2) v := by
  have h₁ := S.penaltyZ_pos (G := G) β
  have h₂ := S.penaltyZ_pos (G := G) γ
  have hmid : S.penaltyWeight β v * S.penaltyWeight γ v =
      (S.penaltyWeight ((β + γ) / 2) v) ^ 2 := by
    unfold StepData.penaltyWeight
    rw [← Real.exp_add, sq, ← Real.exp_add]
    congr 1
    ring
  have hp : 0 ≤ S.penaltyWeight ((β + γ) / 2) v := (Real.exp_pos _).le
  calc
    _ = Real.sqrt ((S.penaltyZ β G * S.penaltyZ γ G)⁻¹ *
        (S.penaltyWeight β v * S.penaltyWeight γ v)) := by
      congr 1
      rw [mul_inv_rev]
      ring
    _ = _ := by
      rw [hmid, Real.sqrt_mul (inv_nonneg.mpr (mul_nonneg h₁.le h₂.le)),
        Real.sqrt_inv, Real.sqrt_sq hp]

/-- Hellinger affinity of two original one-link noises with a common prediction. -/
theorem link_noise_affinity (β γ : ℝ) (q : G.El) :
    (∫ v : G.El, Real.sqrt (((S.penaltyZ β G)⁻¹ * S.penaltyWeight β (v*q⁻¹)) *
      ((S.penaltyZ γ G)⁻¹ * S.penaltyWeight γ (v*q⁻¹))) ∂G.probHaar) =
      (Real.sqrt (S.penaltyZ β G * S.penaltyZ γ G))⁻¹ *
        S.penaltyZ ((β + γ) / 2) G := by
  simp_rw [midpoint_link_density]
  rw [integral_const_mul]
  congr 1
  exact (measurePreserving_mul_right G.probHaar q⁻¹).integral_comp
    ((Homeomorph.mulRight q⁻¹).measurableEmbedding) (S.penaltyWeight ((β + γ) / 2))



/-- The original product noise has one independent affinity factor per output bond. -/
theorem noise_affinity (β γ : ℝ) (Q : Config G c) :
    (∫ V, Real.sqrt (S.noise β Q V * S.noise γ Q V) ∂(prior G c)) =
    ((Real.sqrt (S.penaltyZ β G * S.penaltyZ γ G))⁻¹ *
      S.penaltyZ ((β + γ) / 2) G) ^ Fintype.card (Edge (Site c)) := by
  let w (x : ℝ) (v : G.El) := (S.penaltyZ x G)⁻¹ * S.penaltyWeight x v
  have hw (x : ℝ) (v : G.El) : 0 ≤ w x v :=
    mul_nonneg (inv_nonneg.mpr (S.penaltyZ_pos (G := G) x).le) (Real.exp_pos _).le
  have h (V : Config G c) :
      Real.sqrt (S.noise β Q V * S.noise γ Q V) =
      ∏ b, Real.sqrt (w β (V b * (Q b)⁻¹) * w γ (V b * (Q b)⁻¹)) := by
    unfold StepData.noise
    rw [← Finset.prod_mul_distrib]
    exact Real.sqrt_prod _ (fun b _ => mul_nonneg (hw _ _) (hw _ _))
  simp_rw [h]
  unfold prior
  rw [integral_fintype_prod_eq_prod (fun (b : Edge (Site c)) v =>
    Real.sqrt (w β (v * (Q b)⁻¹) * w γ (v * (Q b)⁻¹)))]
  simp_rw [show ∀ b, (∫ v, Real.sqrt (w β (v * (Q b)⁻¹) * w γ (v * (Q b)⁻¹)) ∂G.probHaar) =
    (Real.sqrt (S.penaltyZ β G * S.penaltyZ γ G))⁻¹ * S.penaltyZ ((β+γ)/2) G from
      fun b => link_noise_affinity S β γ (Q b)]
  simp

/-- Summing over the original shared site and bond tags retains the product formula. -/
theorem tagged_step_affinity (h : S.patch.Branches S.kernel G) (β γ : ℝ) (U : Config G f) :
    (∑ t : S.Choices, ∫ V, Real.sqrt ((S.likelihood U t * S.noise β (S.prediction U t) V) *
      (S.likelihood U t * S.noise γ (S.prediction U t) V)) ∂(prior G c)) =
    ((Real.sqrt (S.penaltyZ β G * S.penaltyZ γ G))⁻¹ *
      S.penaltyZ ((β + γ) / 2) G) ^ Fintype.card (Edge (Site c)) := by
  have hf (t : S.Choices) (V : Config G c) :
      Real.sqrt ((S.likelihood U t * S.noise β (S.prediction U t) V) *
        (S.likelihood U t * S.noise γ (S.prediction U t) V)) =
      S.likelihood U t * Real.sqrt (S.noise β (S.prediction U t) V *
        S.noise γ (S.prediction U t) V) := by
    rw [show (S.likelihood U t * S.noise β (S.prediction U t) V) *
        (S.likelihood U t * S.noise γ (S.prediction U t) V) =
      (S.likelihood U t)^2 * (S.noise β (S.prediction U t) V *
        S.noise γ (S.prediction U t) V) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (S.likelihood_pos U t)]
  simp_rw [hf, integral_const_mul, noise_affinity, ← Finset.sum_mul, S.chosen h U, one_mul]

end YM.OctoberReview
