import ChargeLimit.FlowExponent

/-! Pairing with every future causal vector detects precisely the
future cone, including its vertex and null boundary. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

open Tubes Physical

lemma pairing_formula (p : Fin 4 → ℝ) (v : X) :
    lorentzForm p v = v 3 * p 3 - ⟪spacePart v,spacePart (WithLp.toLp 2 p)⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [lorentzForm,metric,spacePart,Fin.sum_univ_four,Fin.sum_univ_three]
  ring

theorem cone_of_dual (h : ∀ v : X, weakFuture v → 0 ≤ lorentzForm p v) : cone p := by
  let q : X := WithLp.toLp 2 p
  have hp : 0 ≤ p 3 := by
    have hh := h (atTime 1) (weak_iff.mpr (strictFuture.gap (time_future one_pos)).le)
    simpa only [pairing_formula,time_atTime,time_space,inner_zero_left,one_mul,sub_zero] using hh
  let v := q + atTime (‖spacePart q‖ - q 3)
  have ht : v 3 = ‖spacePart q‖ := by simp [v]
  have hv : spacePart v = spacePart q := by
    change spacePart q + spacePart (atTime _) = _
    rw [time_space,add_zero]
  have he := h v (weak_iff.mpr (by rw [ht,hv]))
  rw [pairing_formula,ht,hv] at he
  change 0 ≤ ‖spacePart q‖ * p 3 - ⟪spacePart q,spacePart q⟫_ℝ at he
  rw [real_inner_self_eq_norm_sq,pow_two] at he
  change weakFuture q
  apply weak_iff.mpr
  rcases (norm_nonneg (spacePart q)).eq_or_lt with hm|hm
  · rw [← hm]
    exact hp
  exact le_of_mul_le_mul_left (sub_nonneg.mp he) hm

lemma lorentz_scale (p : Fin 4 → ℝ) (v : X) (r : ℝ) :
    lorentzForm p (r • v) = r * lorentzForm p v := by
  unfold lorentzForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change metric i * p i * (r * v i) = r * (metric i * p i * v i)
  rw [mul_left_comm]

end ChargeLimit.Heat
