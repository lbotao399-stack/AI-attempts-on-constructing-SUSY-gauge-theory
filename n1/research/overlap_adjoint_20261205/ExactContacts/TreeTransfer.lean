import ExactContacts.RadialPrice
import ExactContacts.TubeSize

/-!
# The exact radius power after the analytic transfer and the tree cancellation
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open Marked
variable {v : ℕ} {r c L Z ρ R : ℝ}

def cubeCost := ((46656:ℝ)^4 * 32^3)⁻¹

theorem cubeCost_positive : 0 < cubeCost := by unfold cubeCost; positivity

theorem radius_power (w : 0 < v) (p : 0 < r) (q : r ≤ 1) :
    linkFraction (4*r)^(v-1) * (cubeCost^v * r^(9*v+3)) ≤
      linkFraction r^(4*v) := by
  have u := link_upper (show 0 < 4*r by positivity)
  rw [show (8*(4*r))^3 = 32^3*r^3 by ring] at u
  have b : linkFraction (4*r)^(v-1) ≤ ((32:ℝ)^3)^v * (r^3)^(v-1) := by
    refine (pow_le_pow_left₀ (link_nonneg _) u _).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by positivity)
  have := cubeCost_positive
  refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (link_lower p q) _)
  rw [mul_mul_mul_comm,←mul_pow,←pow_mul r,←pow_add,show 3*(v-1)+(9*v+3)=12*v by omega,
    show (32:ℝ)^3*cubeCost = ((1/46656)^4:ℝ) by norm_num [cubeCost],
    show r^3/46656=(1/46656)*r^3 by ring, mul_pow,←pow_mul,←pow_mul,←Nat.mul_assoc]
theorem cancel_tree (w : 0 < v) (p : 0 < r) (q : r ≤ 1) (s : 0 ≤ c) (t : 0 ≤ L)
    (a : L*c^v*linkFraction r^(4*v) ≤ linkFraction (4*r)^(v-1)*Z) :
    L*(c*cubeCost)^v*r^(9*v+3) ≤ Z := by
  apply le_of_mul_le_mul_left _ (pow_pos (link_positive (show 0 < 4*r by positivity)) (v-1))
  rw [mul_pow,←mul_assoc L,mul_assoc (L * c^v),mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (radius_power w p q) (by positivity)).trans a


theorem tree_scale (w : 0 < v) (p : 0 < ρ) (q : ρ ≤ 1) (h : 0 < R) :
    (ρ^12)^v * R⁻¹^(9*v+3) ≤ (ρ/R)^(9*v+3) := by
  rw [div_eq_mul_inv,mul_pow,←pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.le q (by omega)) (by positivity)

end ExactContacts.Radial
