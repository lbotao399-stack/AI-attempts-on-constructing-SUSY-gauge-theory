import RadiusCost

/-!
# Absorb every fixed product of smaller-radius costs

The last replacement incurs no such cost. For the previous replacements
one gap in the schedule already pays for the full loss.
-/
noncomputable section
open Filter Real
namespace LocalCharge
variable {p : ℝ}

theorem cost_exp {t u : ℝ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (sep : Real.exp (t ^ (2*p)) ≤ u) (m : ℕ)
    (large : (m : ℝ) + (p-1/2) ≤ (p-1/2) * t^(p/4)) :
    scale p t ^ m * weight p u ≤ weight p t := by
  have t0 : 0 < t := by linarith
  have u0 : 0 < u := (Real.exp_pos _).trans_le sep
  have g := Real.log_le_log (Real.exp_pos _) sep
  rw [Real.log_exp] at g
  have cost := mul_le_mul_of_nonneg_left large (Real.rpow_pos_of_pos t0 (7*p/4)).le
  rw [mul_left_comm (t^(7*p/4)) (p-1/2), ← Real.rpow_add t0,
    show 7*p/4 + p/4 = 2*p by ring] at cost
  have high := mul_le_mul_of_nonneg_left g (show 0 ≤ p - 1/2 by linarith)
  have low := mul_le_mul_of_nonneg_left (bill_log hp ht) (show 0 ≤ p - 1/2 by linarith)
  unfold scale weight bill
  unfold bill at low
  rw [Real.rpow_def_of_pos u0, Real.rpow_def_of_pos t0 (1/2-p), ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_le_exp]
  linarith only [low, high, cost]

theorem absorb {I : Type} {f : Filter I} {t u : I → ℝ} (hp : 2 ≤ p)
    (ht : Tendsto t f atTop) (gap : ∀ᶠ i in f, Real.exp (t i ^ (2*p)) ≤ u i)
    (m : ℕ) : ∀ᶠ i in f, scale p (t i) ^ m * weight p (u i) ≤ weight p (t i) := by
  have d : 0 < p - 1/2 := by linarith
  have grow := (tendsto_rpow_atTop (show 0 < p/4 by linarith)).comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop 1), gap,
    grow.eventually (eventually_ge_atTop (((m : ℝ) + (p-1/2))/(p-1/2)))] with i a b c
  exact cost_exp hp a b m (by rw [mul_comm (p-1/2)]; exact (div_le_iff₀ d).mp c)

theorem vanish_weight {I : Type} {f : Filter I} {t : I → ℝ} (hp : 2 ≤ p)
    (ht : Tendsto t f atTop) : Tendsto (fun i => weight p (t i)) f (nhds 0) := by
  unfold weight
  rw [show (1:ℝ)/2 - p = -(p - 1/2) by ring]
  exact (tendsto_rpow_neg_atTop (show 0 < p - 1/2 by linarith)).comp ht

#print axioms LocalCharge.cost_exp
#print axioms LocalCharge.absorb
#print axioms LocalCharge.vanish_weight
end LocalCharge
