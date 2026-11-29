-- SPDX-License-Identifier: Apache-2.0
import OctoberOutputComparison

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
open scoped BigOperators

/-- Vary the full incoming field at a fixed, exact outgoing configuration.
    The two predictor and site-tag distributions may differ. -/
theorem density_incoming_comparison {c f : Side} (S : StepData c f) {G : Gauge}
    (h : S.patch.Branches S.kernel G) (β : ℝ) (hb : 0 ≤ β * S.kernel.penalty)
    (U W : Config G f) (V : Config G c) :
    S.density β U V ≤ Real.exp (2 * (β * S.kernel.penalty)) ^ Fintype.card (Edge (Site c)) *
      S.density β W V := by
  let A := Real.exp (2 * (β * S.kernel.penalty))
  let M := Fintype.card (Edge (Site c))
  have hn (Q R : Config G c) : S.noise β Q V ≤ A ^ M * S.noise β R V := by
    have he (i : Edge (Site c)) :
        (S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i * (Q i)⁻¹) ≤
          A * ((S.penaltyZ β G)⁻¹ * S.penaltyWeight β (V i * (R i)⁻¹)) := by
      have hh : S.penaltyWeight β (V i * (Q i)⁻¹) ≤
          A * S.penaltyWeight β (V i * (R i)⁻¹) := by
        unfold A StepData.penaltyWeight
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hq := (G.price_range (V i * (Q i)⁻¹)).1
        have hr := (G.price_range (V i * (R i)⁻¹)).2
        nlinarith [mul_nonneg hb hq, mul_nonneg hb (sub_nonneg.mpr hr)]
      calc
        _ ≤ (S.penaltyZ β G)⁻¹ * (A * S.penaltyWeight β (V i * (R i)⁻¹)) :=
          mul_le_mul_of_nonneg_left hh (inv_pos.mpr (S.penaltyZ_pos β)).le
        _ = _ := by ring
    unfold StepData.noise
    calc
      _ ≤ ∏ i : Edge (Site c), (A * ((S.penaltyZ β G)⁻¹ *
            S.penaltyWeight β (V i * (R i)⁻¹))) :=
        Finset.prod_le_prod
          (fun i _ => mul_nonneg (inv_pos.mpr (S.penaltyZ_pos β)).le (Real.exp_pos _).le)
          (fun i _ => he i)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [M]
  have ht (Q : Config G c) : S.noise β Q V ≤ A ^ M * S.density β W V := by
    calc
      _ = ∑ t, S.likelihood W t * S.noise β Q V := by
        rw [← Finset.sum_mul, recovered_chosen S h W, one_mul]
      _ ≤ ∑ t, S.likelihood W t * (A ^ M * S.noise β (S.prediction W t) V) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hn Q _) (S.likelihood_pos W t)
      _ = _ := by
        unfold StepData.density
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
  calc
    _ ≤ ∑ t, S.likelihood U t * (A ^ M * S.density β W V) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ht _) (S.likelihood_pos U t)
    _ = _ := by rw [← Finset.sum_mul, recovered_chosen S h U, one_mul]

#print axioms density_incoming_comparison
end OctoberRecovery
