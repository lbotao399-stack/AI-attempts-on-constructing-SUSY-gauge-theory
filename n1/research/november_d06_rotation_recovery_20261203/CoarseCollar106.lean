import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite metric/cap arithmetic and independent-product probability bound.
This file does not axiomatize the physical Wilson law or claim H3. -/

namespace D06.CoarseCollar106

/-- The two cap centers cannot both be near a prescribed target in any metric. -/
theorem avoid_one_target {X : Type*} [PseudoMetricSpace X] (u v w : X)
    (δ s : ℝ) (hsep : 2 * (δ + s) < dist u v) :
    (∀ x : X, dist x u ≤ s → δ < dist x w) ∨
      (∀ x : X, dist x v ≤ s → δ < dist x w) := by
  by_cases hu : δ + s < dist u w
  · left
    intro x hx
    have he := dist_triangle u x w
    rw [dist_comm u x] at he
    linarith
  · right
    intro x hx
    have hv := dist_triangle u w v
    have he := dist_triangle w x v
    rw [dist_comm w x] at he
    linarith

theorem center_arithmetic :
    (24/25:ℝ)^2 + (7/25:ℝ)^2 = 1 ∧
    2*(1/8+1/16:ℝ) < 14/25 ∧
    (2/25:ℝ) < (1/3:ℝ)^2 ∧
    (1/3+1/16:ℝ) < 1/2 := by norm_num

/-- Re(q) equals 1−(chord from mode)^2/2. -/
theorem cap_density_loss (ch : ℝ) (hc : 0 ≤ ch) (hu : ch ≤ 1/2) :
    ch^2 / 2 ≤ 1/8 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1/2 + ch by linarith)]

theorem packing_decay (q : ℝ) (hq : q ≤ 1) (J : ℕ) :
    (1-q)^J ≤ Real.exp (-((J:ℝ)*q)) := by
  have hb : 1-q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hq) hb J
  calc
    (1-q)^J ≤ (Real.exp (-q))^J := hp
    _ = Real.exp ((J:ℝ) * (-q)) := (Real.exp_nat_mul (-q) J).symm
    _ = _ := by congr 1; ring

theorem angle_loss (δ θ : ℝ) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (h : θ ≤ 5*δ) :
    θ^2/2 ≤ 25*δ^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*δ+θ by linarith)]

theorem calendar_powers :
    (4:ℝ)-4/8 = 7/2 ∧ 4*(1/4:ℝ)-4/8 = 1/2 := by norm_num

#print axioms avoid_one_target
#print axioms center_arithmetic
#print axioms cap_density_loss
#print axioms packing_decay
#print axioms angle_loss
#print axioms calendar_powers

end D06.CoarseCollar106
