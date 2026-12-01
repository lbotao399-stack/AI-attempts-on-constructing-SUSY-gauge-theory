-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Block
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Stiffness response of a frame-and-bond tag observable at prescribed field endpoints. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
open scoped BigOperators
namespace PosteriorResponse

variable {c f : Side} {G : Gauge} (S : StepData c f)

/-- The energy of the actual tag prediction at this coarse connection. -/
def energy (U : Config G f) (V : Config G c) (t : S.Choices) : ℝ :=
  S.kernel.penalty * ∑ e, G.price (V e * (S.prediction U t e)⁻¹)

def moment (β : ℝ) (U : Config G f) (V : Config G c) (F : S.Choices → ℝ) : ℝ :=
  ∑ t, S.likelihood U t * F t * Real.exp (-β * energy S U V t)

theorem noise_factor (β : ℝ) (U : Config G f) (V : Config G c) (t : S.Choices) :
    S.noise β (S.prediction U t) V =
      ((S.penaltyZ β G)⁻¹)^Fintype.card (Edge (Site c)) * Real.exp (-β * energy S U V t) := by
  unfold StepData.noise StepData.penaltyWeight energy
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [← Finset.mul_sum]
  ring

theorem moment_positive (h : S.patch.Branches S.kernel G) (β : ℝ) (U : Config G f)
    (V : Config G c) : 0 < moment S β U V (fun _ => 1) := by
  have hex : ∃ t, 0 < S.likelihood U t := by
    by_contra! hn
    have hz : ∀ t, S.likelihood U t = 0 := fun t => le_antisymm (hn t) (S.likelihood_pos U t)
    simpa [hz] using S.chosen h U
  obtain ⟨t, ht⟩ := hex
  unfold moment
  apply Finset.sum_pos'
  · intro i _
    exact mul_nonneg (mul_nonneg (S.likelihood_pos U i) zero_le_one) (Real.exp_pos _).le
  · exact ⟨t, Finset.mem_univ _, mul_pos (mul_pos ht zero_lt_one) (Real.exp_pos _)⟩

/-- The ratio uses exactly the noise and the density of the October transition. -/
theorem actual_readout (β : ℝ) (U : Config G f) (V : Config G c) (F : S.Choices → ℝ) :
    (∑ t, S.likelihood U t * F t * S.noise β (S.prediction U t) V) / S.density β U V =
      moment S β U V F / moment S β U V (fun _ => 1) := by
  have hZ : ((S.penaltyZ β G)⁻¹)^Fintype.card (Edge (Site c)) ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero (S.penaltyZ_pos β).ne')
  unfold StepData.density moment
  simp_rw [noise_factor S, mul_one]
  simp_rw [mul_left_comm (S.likelihood U _) (((S.penaltyZ β G)⁻¹)^_),
    mul_left_comm (S.likelihood U _ * F _) (((S.penaltyZ β G)⁻¹)^_)]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hZ]

theorem moment_derivative (β : ℝ) (U : Config G f) (V : Config G c) (F : S.Choices → ℝ) :
    HasDerivAt (fun b => moment S b U V F)
      (-(moment S β U V (fun t => F t * energy S U V t))) β := by
  unfold moment
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro t _
  have h := ((hasDerivAt_id β).neg.mul_const (energy S U V t)).exp.const_mul
    (S.likelihood U t * F t)
  apply h.congr_deriv
  dsimp
  ring

/-- The derivative is minus the covariance with the complete outgoing penalty. -/
theorem conditioned_derivative (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (V : Config G c) (F : S.Choices → ℝ) :
    HasDerivAt (fun b => (∑ t, S.likelihood U t * F t * S.noise b (S.prediction U t) V) /
      S.density b U V)
      (moment S β U V F / moment S β U V (fun _ => 1) *
       (moment S β U V (energy S U V) / moment S β U V (fun _ => 1)) -
       moment S β U V (fun t => F t * energy S U V t) / moment S β U V (fun _ => 1)) β := by
  simp_rw [actual_readout S]
  have hZ := (moment_positive S h β U V).ne'
  have hd := (moment_derivative S β U V F).div
    (moment_derivative S β U V (fun _ => 1)) hZ
  simp only [one_mul] at hd
  apply hd.congr_deriv
  field_simp
  ring

/-- Centering at the actual conditioned mean gives the exact sign of the energy response. -/
theorem energy_derivative (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (V : Config G c) :
    let e := energy S U V
    let Z := moment S β U V (fun _ => 1)
    let a := moment S β U V e / Z
    HasDerivAt (fun b => (∑ t, S.likelihood U t * e t * S.noise b (S.prediction U t) V) /
      S.density b U V) (-(moment S β U V (fun t => (e t - a)^2) / Z)) β := by
  dsimp only
  let e := energy S U V
  let Z := moment S β U V (fun _ => 1)
  let a := moment S β U V e / Z
  have hZ : Z ≠ 0 := (moment_positive S h β U V).ne'
  have hc : moment S β U V (fun t => (e t - a)^2) =
      moment S β U V (fun t => e t * e t) - 2 * a * moment S β U V e + a^2 * Z := by
    unfold Z moment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    ring
  apply (conditioned_derivative S h β U V e).congr_deriv
  change a*a-moment S β U V (fun t => e t * e t)/Z =
    -(moment S β U V (fun t => (e t-a)^2)/Z)
  rw [hc]
  dsimp only [a]
  field_simp
  ring

/-- The response is strictly negative precisely if a positive-weight tag differs
    from the conditioned mean. The test includes configurations with zero tag weights. -/
theorem strict_energy_test (h : S.patch.Branches S.kernel G) (β : ℝ)
    (U : Config G f) (V : Config G c) :
    let e := energy S U V
    let Z := moment S β U V (fun _ => 1)
    let a := moment S β U V e / Z;
    -(moment S β U V (fun t => (e t-a)^2) / Z) < 0 ↔
      ∃ t, 0 < S.likelihood U t ∧ e t ≠ a := by
  intro e Z a
  have hZ : 0 < Z := moment_positive S h β U V
  rw [neg_lt_zero, div_pos_iff_of_pos_right hZ]
  unfold moment
  rw [Finset.sum_pos_iff_of_nonneg (fun t _ =>
    mul_nonneg (mul_nonneg (S.likelihood_pos U t) (sq_nonneg _)) (Real.exp_pos _).le)]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro t
  rw [mul_pos_iff_of_pos_right (Real.exp_pos _), mul_pos_iff]
  simp [not_lt_of_ge (S.likelihood_pos U t), sq_pos_iff, sub_ne_zero]

end PosteriorResponse
#print axioms PosteriorResponse.noise_factor
#print axioms PosteriorResponse.moment_positive
#print axioms PosteriorResponse.actual_readout
#print axioms PosteriorResponse.moment_derivative
#print axioms PosteriorResponse.conditioned_derivative
#print axioms PosteriorResponse.energy_derivative
#print axioms PosteriorResponse.strict_energy_test
end OctoberRecovery
