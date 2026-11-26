-- SPDX-License-Identifier: Apache-2.0
import OctoberMarkedNoiseLaw

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {c f : Side} (S : StepData c f) {G : Gauge}

/-- Conditional on all site frames, sum the independent predictor choices at each bond.
    A predictor mark may depend on every sampled frame. -/
theorem marked_tag_product (U : Config G f) (A : S.SitesChoice → ℝ)
    (F : S.SitesChoice → Edge (Site c) → S.patch.Points → ℝ) :
    (∑ t : S.Choices, S.likelihood U t * (A t.1 * ∏ e, F t.1 e (t.2 e))) =
      ∑ r : S.SitesChoice,
        ((∏ x, S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (r x)) * A r) *
        ∏ e, ∑ i : S.patch.Points, S.patch.predictorMass S.kernel (S.connector U r e) i * F r e i := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp only [StepData.likelihood]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib]
  ring

theorem recovered_chosen (h : S.patch.Branches S.kernel G) (U : Config G f) :
    ∑ t, S.likelihood U t = 1 := by
  have hm := marked_tag_product S U (fun _ => 1) (fun _ _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, S.patch.predictorMass_sum] at hm
  rw [hm, ← Fintype.prod_sum]
  simp [S.patch.frameMass_sum h]

/-- A product observable under the original October transition needs only the outer
    sum over shared site frames. All bond tags and thermal link noises integrate locally. -/
theorem density_given_frames (β : ℝ) (U : Config G f) (F : Edge (Site c) → G.El → ℝ)
    (hi : ∀ t : S.Choices, Integrable (fun V : Config G c =>
      S.noise β (S.prediction U t) V * ∏ e, F e (V e)) (prior G c)) :
    (∫ V, S.density β U V * (∏ e, F e (V e)) ∂prior G c) =
      ∑ r : S.SitesChoice, (∏ x, S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (r x)) *
        ∏ e, ∑ i : S.patch.Points, S.patch.predictorMass S.kernel (S.connector U r e) i *
          ∫ u : G.El, ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β u) *
            F e (u * S.patch.predict S.kernel (S.connector U r e) i) ∂G.probHaar := by
  rw [marked_density_product S β U F hi]
  simpa only [mul_one, one_mul, StepData.prediction] using
    (marked_tag_product S U (fun _ => (1 : ℝ)) (fun r e i =>
      ∫ u : G.El, ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β u) *
        F e (u * S.patch.predict S.kernel (S.connector U r e) i) ∂G.probHaar))

#print axioms marked_tag_product
#print axioms recovered_chosen
#print axioms density_given_frames
end OctoberRecovery
