import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- R162 finite algebra only. No probability convergence theorem is formalized. -/
namespace D06CubeNeutral162

theorem jensen_roster (m2 mu twoM : ℚ)
    (ha : m2 = 20) (hb : mu = 8) (hc : twoM = 8) :
    (m2 + mu + twoM) / 4 = 9 := by
  rw [ha,hb,hc]; norm_num

theorem restricted_sign_norm (normT rowNorm : ℚ)
    (hT : normT = 6) (hr : rowNorm = 8/3) :
    normT - 2 * rowNorm = 2/3 := by
  rw [hT,hr]; norm_num

def cubePrice (x : ℚ) : ℚ := (9/2)*(2+x)^2 + (9/8)*(2-x)^2

theorem wick_price (x : ℚ) :
    (3/4) * (6*(2+x)^2 + (2/3) * ((3/2)*(2-x))^2) = cubePrice x := by
  unfold cubePrice; ring

theorem lower_cube_price (x : ℚ) (h : (16:ℚ)/81 < x) :
    (37013:ℚ)/1458 < cubePrice x := by
  unfold cubePrice
  have hn : 0 ≤ (x - 16/81)^2 := sq_nonneg _
  nlinarith

theorem joint_repair_coefficient (Base Mixed Error Sq : ℚ)
    (X : ℚ) (h : X = Base + (1/3)*Mixed - (1/3)*Error + Sq) :
    X - Base - (1/3)*Mixed = -(1/3)*Error + Sq := by rw [h]; ring

theorem odd_gain_scale : (1:ℚ)/2 + 1/8 = 5/8 := by norm_num

#print axioms jensen_roster
#print axioms restricted_sign_norm
#print axioms wick_price
#print axioms lower_cube_price
#print axioms joint_repair_coefficient
#print axioms odd_gain_scale
end D06CubeNeutral162
