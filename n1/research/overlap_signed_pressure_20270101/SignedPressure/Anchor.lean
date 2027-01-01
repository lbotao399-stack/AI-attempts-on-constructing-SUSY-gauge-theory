import SignedPressure.Horizon

/-! One point controls both normalized partition functions. The sign of the *integrated* difference matters only for the bound on the sum of the two deficits. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory
namespace SignedPressure

open SlopeSelection
theorem common_cap {a p V θ U B : ℝ} (t : 0 < θ) (v : 0 < V)
    (r : 0 < a) (s : 0 < p) (ar : a ≤ Real.exp (U*V)) (ps : p ≤ Real.exp (U*V))
    (c : θ*(Real.log p/V - Real.log a/V) +
      2*Real.exp (θ * -(Real.log p/V)) ≤ B) :
    let R := |B/θ + U|
    Real.exp (-(R*V)) ≤ p ∧ Real.exp (-(R*V)) ≤ a := by
  have x := Real.log_le_log r ar
  have y := Real.log_le_log s ps
  rw [Real.log_exp] at x y
  have m : -(Real.log p/V) - Real.log a/V ≤ B/θ := by
    apply (le_div_iff₀ t).mpr
    linarith [Real.add_one_le_exp (θ * -(Real.log p/V))]
  have h := (div_le_iff₀ v).mpr x
  have k := (div_le_iff₀ v).mpr y
  have w := le_abs_self (B/θ + U)
  constructor
  · exact (Real.le_log_iff_exp_le s).mp (by rw [← neg_mul]; exact (le_div_iff₀ v).mp (by linarith))
  · exact (Real.le_log_iff_exp_le r).mp (by rw [← neg_mul]; exact (le_div_iff₀ v).mp (by linarith))

theorem below_ticket {l r θ M : ℝ} {g f : ℝ → ℝ} (a : l < r) (t : 0 < θ)
    (b : ContinuousOn g (Icc l r)) (d : ContinuousOn f (Icc l r))
    (w : (∫ x in Icc l r, g x) ≤ 1) (p : (∫ x in Icc l r, f x) ≤ M) :
    ∃ x ∈ Icc l r, θ*g x + 2*f x ≤ (θ+2*M)/(r-l) := by
  refine below_average a ((continuousOn_const.mul b).add (continuousOn_const.mul d)) ?_
  rw [intervalIntegral.integral_of_le a.le, ← integral_Icc_eq_integral_Ioc,
    integral_add (b.integrableOn_Icc.const_mul θ) (d.integrableOn_Icc.const_mul 2),
    integral_const_mul,integral_const_mul]
  linarith [mul_le_mul_of_nonneg_left w t.le]

end SignedPressure

#print axioms SignedPressure.common_cap
#print axioms SignedPressure.below_ticket
