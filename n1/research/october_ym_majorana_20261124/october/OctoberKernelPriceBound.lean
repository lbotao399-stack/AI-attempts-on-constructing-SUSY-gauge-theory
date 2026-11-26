-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Block

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
open scoped BigOperators

/-- An explicit bound reproduces the October density_bound supplier for every real stiffness. -/
theorem kernel_price_bound {c f : Side} (S : StepData c f) {G : Gauge}
    (h : S.patch.Branches S.kernel G) (β : ℝ) :
    ∃ C : ℝ, ∀ U : Config G f, ∀ V, S.density β U V ≤ C := by
  let A := (S.penaltyZ β G)⁻¹ * Real.exp (|β * S.kernel.penalty| * 2)
  have ha : 0 ≤ (S.penaltyZ β G)⁻¹ := (inv_pos.mpr (S.penaltyZ_pos β)).le
  have hb (u : G.El) : S.penaltyWeight β u ≤ Real.exp (|β * S.kernel.penalty| * 2) := by
    apply Real.exp_le_exp.mpr
    have hp := G.price_range u
    calc
      -β * S.kernel.penalty * G.price u = -(β*S.kernel.penalty) * G.price u := by ring
      _ ≤ |β*S.kernel.penalty| * G.price u := mul_le_mul_of_nonneg_right (neg_le_abs _) hp.1
      _ ≤ _ := mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _)
  refine ⟨A ^ Fintype.card (Edge (Site c)), fun U V => ?_⟩
  have hn (Q : Config G c) : S.noise β Q V ≤ A ^ Fintype.card (Edge (Site c)) := by
    calc
      _ ≤ ∏ _ : Edge (Site c), A := Finset.prod_le_prod
        (fun i _ => mul_nonneg ha (Real.exp_pos _).le)
        (fun i _ => mul_le_mul_of_nonneg_left (hb (V i * (Q i)⁻¹)) ha)
      _ = _ := by simp
  calc
    _ ≤ ∑ t, S.likelihood U t * A^Fintype.card (Edge (Site c)) :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hn (S.prediction U t)) (S.likelihood_pos U t)
    _ = _ := by rw [← Finset.sum_mul, S.chosen h U, one_mul]

#print axioms kernel_price_bound
end OctoberRecovery
