import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

/-- Quarter-power required after the unpaired count. -/
theorem path_margin {m j eps loss : ℝ}
    (hm : 1 ≤ m) (hj : 0 ≤ j) (he : eps ≤ 3/2) (hl : loss ≤ 1/4) :
    1/4 ≤ m/2 + (3/2-eps)*j - loss := by
  linarith [mul_nonneg (sub_nonneg.mpr he) hj]

theorem terminal_price (h k : ℝ) (hk : 0 ≤ k) :
    min (h^4) k ≤ h^2 * Real.sqrt k := by
  have hs := Real.sq_sqrt hk
  rcases le_total (h^2) (Real.sqrt k) with H | H
  · refine (min_le_left _ _).trans ?_
    calc
      h^4 = h^2 * h^2 := by ring
      _ ≤ h^2 * Real.sqrt k := mul_le_mul_of_nonneg_left H (sq_nonneg _)
  · refine (min_le_right _ _).trans ?_
    calc
      k = Real.sqrt k * Real.sqrt k := by rw [← sq, hs]
      _ ≤ h^2 * Real.sqrt k := mul_le_mul_of_nonneg_right H (Real.sqrt_nonneg _)

theorem two_inverse_squares (h k : ℝ) (hh : 0 ≤ h) (hk : h ≤ k) :
    h ^ 4 ≤ h ^ 2 * k ^ 2 := by
  rw [show h ^ 4 = h ^ 2 * h ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hk _) (sq_nonneg _)

theorem ray_cycle (s : ℝ) (hs : 2 ≤ s) :
    s/2 - (s-1)/4 = (s+1)/4 ∧ 3/8 ≤ s/2 - (s-1)/4 := by
  constructor <;> linarith

theorem ray_omission {ε : ℝ} (he : ε ≤ 1/8) : (1/2 : ℝ) - 1/8 - ε ≥ 1/4 := by
  linarith

theorem grid_exceptional {ε : ℝ} (he : ε ≤ 1/40) :
    (2 : ℝ) + (-4 + 1/4)/2 - ε ≥ 1/10 := by
  linarith

theorem ray_exceptional {ε : ℝ} (he : ε ≤ 1/8) :
    (2 : ℝ) + (-4 + 9/4)/2 - ε ≥ 1 := by
  linarith

theorem taylor_gain (w : ℝ) : 4 + (w-4+1/20) - (w+1) = -19/20 := by
  ring

theorem layer_spare {L n t : ℝ} (ht : 0 ≤ t) (h : L * t ≤ 1)
    (hcost : n ≤ L) : n * t ≤ 1 :=
  (mul_le_mul_of_nonneg_right hcost ht).trans h

#print axioms Overlap.GaugeIncidence.path_margin
#print axioms Overlap.GaugeIncidence.terminal_price
#print axioms Overlap.GaugeIncidence.two_inverse_squares
#print axioms Overlap.GaugeIncidence.ray_cycle
#print axioms Overlap.GaugeIncidence.ray_omission
#print axioms Overlap.GaugeIncidence.grid_exceptional
#print axioms Overlap.GaugeIncidence.ray_exceptional
#print axioms Overlap.GaugeIncidence.taylor_gain
#print axioms Overlap.GaugeIncidence.layer_spare

end Overlap.GaugeIncidence
