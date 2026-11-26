-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {c f : Side} {G : Gauge} (S : StepData c f) {β : ℝ}

/-- Uniform two-sided bounds for the actual tag-summed October density. -/
theorem tag_density_sandwich (h : S.patch.Branches S.kernel G) (hb : 0 ≤ β)
    (U : Config G f) (V : Config G c) :
    ((S.penaltyZ β G)⁻¹ * Real.exp (-(β * S.kernel.penalty) * 2)) ^
      Fintype.card (Edge (Site c)) ≤ S.density β U V ∧
    S.density β U V ≤ (S.penaltyZ β G)⁻¹ ^ Fintype.card (Edge (Site c)) := by
  let a := (S.penaltyZ β G)⁻¹
  let q := Real.exp (-(β * S.kernel.penalty) * 2)
  have ha : 0 ≤ a := (inv_pos.mpr (S.penaltyZ_pos (G := G) β)).le
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hz : 0 ≤ β * S.kernel.penalty := mul_nonneg hb S.kernel.penalty_pos.le
  have hw (u : G.El) : q ≤ S.penaltyWeight β u ∧ S.penaltyWeight β u ≤ 1 := by
    have hp := G.price_range u
    unfold StepData.penaltyWeight
    dsimp [q]
    constructor
    · apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hp.2)]
    · apply Real.exp_le_one_iff.mpr
      nlinarith [mul_nonneg hz hp.1]
  have hn (Q : Config G c) : (a*q)^Fintype.card (Edge (Site c)) ≤ S.noise β Q V ∧
      S.noise β Q V ≤ a^Fintype.card (Edge (Site c)) := by
    constructor
    · calc
        _ = ∏ _ : Edge (Site c), a*q := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => mul_nonneg ha hq)
          (fun i _ => mul_le_mul_of_nonneg_left (hw (V i * (Q i)⁻¹)).1 ha)
    · calc
        _ ≤ ∏ _ : Edge (Site c), a := Finset.prod_le_prod
          (fun i _ => mul_nonneg ha (Real.exp_pos _).le)
          (fun i _ => by
            change a * S.penaltyWeight β (V i * (Q i)⁻¹) ≤ a
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hw (V i * (Q i)⁻¹)).2 ha)
        _ = _ := by simp
  constructor
  · calc
      _ = ∑ t, S.likelihood U t * (a*q)^Fintype.card (Edge (Site c)) := by
        rw [← Finset.sum_mul, S.chosen h U, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hn (S.prediction U t)).1 (S.likelihood_pos U t)
  · calc
      _ ≤ ∑ t, S.likelihood U t * a^Fintype.card (Edge (Site c)) := Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hn (S.prediction U t)).2 (S.likelihood_pos U t)
      _ = _ := by rw [← Finset.sum_mul, S.chosen h U, one_mul]

/-- Bounds for every fixed coarse field, with a common unnormalized fine insertion. -/
theorem push_sandwich {L A : ℝ} (h : S.IsKernel β G) (V : Config G c)
    (b : ∀ U, L ≤ S.density β U V ∧ S.density β U V ≤ A)
    (F : Config G f → ℝ) (hf : Integrable F (prior G f)) (hp : ∀ U, 0 ≤ F U) :
    L * (∫ U, F U ∂prior G f) ≤ S.push β F V ∧
    S.push β F V ≤ A * (∫ U, F U ∂prior G f) := by
  unfold StepData.push
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · exact integral_mono (hf.const_mul L) (StepData.push_slice h V F hf)
      (fun U => mul_le_mul_of_nonneg_right (b U).1 (hp U))
  · exact integral_mono (StepData.push_slice h V F hf) (hf.const_mul A)
      (fun U => mul_le_mul_of_nonneg_right (b U).2 (hp U))

/-- An inequality between marked positive densities propagates through each later step. -/
theorem push_preserves_ratio (h : S.IsKernel β G) (k : ℝ) (F E : Config G f → ℝ)
    (hf : Integrable F (prior G f)) (he : Integrable E (prior G f))
    (bound : ∀ U, k * F U ≤ E U) (V : Config G c) : k * S.push β F V ≤ S.push β E V := by
  unfold StepData.push
  simp only [smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_mono ((StepData.push_slice h V F hf).const_mul k) (StepData.push_slice h V E he)
  intro U
  calc
    _ = S.density β U V * (k * F U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound U) (h.positive U V)

/-- Cross-multiplied sector odds, including zero input masses. -/
theorem pushed_odds (h : S.IsKernel β G) {q A : ℝ} (hq : 0 ≤ q) (V : Config G c)
    (bounds : ∀ U, q*A ≤ S.density β U V ∧ S.density β U V ≤ A)
    (F E : Config G f → ℝ) (hf : Integrable F (prior G f)) (he : Integrable E (prior G f))
    (fp : ∀ U, 0 ≤ F U) (ep : ∀ U, 0 ≤ E U) :
    (q * (∫ U, E U ∂prior G f)) * S.push β F V ≤ (∫ U, F U ∂prior G f) * S.push β E V := by
  have hf0 : (0 : ℝ) ≤ ∫ U, F U ∂prior G f := integral_nonneg fp
  have he0 : (0 : ℝ) ≤ ∫ U, E U ∂prior G f := integral_nonneg ep
  calc
    _ ≤ (q * (∫ U, E U ∂prior G f)) * (A * (∫ U, F U ∂prior G f)) :=
      mul_le_mul_of_nonneg_left (push_sandwich S h V bounds F hf fp).2 (mul_nonneg hq he0)
    _ = (∫ U, F U ∂prior G f) * ((q*A) * (∫ U, E U ∂prior G f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (push_sandwich S h V bounds E he ep).1 hf0

#print axioms tag_density_sandwich
#print axioms push_sandwich
#print axioms push_preserves_ratio
#print axioms pushed_odds
end OctoberRecovery
