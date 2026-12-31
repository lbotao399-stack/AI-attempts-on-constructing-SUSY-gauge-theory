import ChargeLimit.FlowCut

/-! Scalar exponential remainder with both endpoints in a
contractive half-plane, including increments of unbounded size. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

lemma damped_square {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    Real.exp (-d * s) * s ^ 2 ≤ 2 / d ^ 2 := by
  have hh := Real.pow_div_factorial_le_exp (d*s) (mul_nonneg hd.le hs) 2
  norm_num [Nat.factorial] at hh
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < d^2)).mpr (by nlinarith)

lemma exp_two_ends {a b : ℂ} {M : ℝ} (ha : ‖exp a‖ ≤ M) (hab : ‖exp (a+b)‖ ≤ M) :
    ‖exp (a+b) - exp a - exp a * b‖ ≤ 3 * M * ‖b‖^2 := by
  have hm := (norm_nonneg _).trans ha
  rcases le_total ‖b‖ 1 with hb|hb
  · rw [exp_add,show exp a * exp b - exp a - exp a * b = exp a * (exp b - 1 - b) by ring,
      norm_mul]
    exact mul_le_mul (ha.trans (by linarith)) (Complex.norm_exp_sub_one_sub_id_le hb)
      (norm_nonneg _) (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hh := add_le_add ((norm_sub_le _ _).trans (add_le_add hab ha))
    (mul_le_mul_of_nonneg_right ha (norm_nonneg b))
  refine hh.trans ?_
  rw [show M + M + M * ‖b‖ = M * (2 + ‖b‖) by ring,mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hm

end ChargeLimit.Heat
