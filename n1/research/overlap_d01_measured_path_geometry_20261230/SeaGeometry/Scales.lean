import SeaGeometry.Packet
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Finite-cutoff bounds for the ceiling, the near volume and the extensive far contribution at the original exponents. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots

def depth (a : ℝ) : ℕ := ⌈a ^ (-(1:ℝ)/20)⌉₊

variable {a d : ℝ} {n : ℕ}

theorem depth_pos (ha : 0 < a) : 0 < depth a := Nat.ceil_pos.mpr (by positivity)

theorem side_bound (ha : 0 < a) (h₁ : a ≤ 1) (r : ℕ) :
    2*((r * depth a : ℕ):ℝ) + 1 ≤ (4*(r:ℝ)+1) * a ^ (-(1:ℝ)/20) := by
  have he : 1 ≤ a ^ (-(1:ℝ)/20) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha h₁ (by norm_num)
  have hd : (depth a:ℝ) < a ^ (-(1:ℝ)/20) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h : (depth a:ℝ) ≤ 2*a ^ (-(1:ℝ)/20) := by linarith
  rw [Nat.cast_mul]
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) r)]

theorem depth_power (ha : 0 < a) :
    a * (a ^ (-(1:ℝ)/20))^4 = a ^ ((4:ℝ)/5) := by
  rw [← Real.rpow_mul_natCast ha.le]
  conv_lhs => lhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_add ha]
  norm_num

theorem near_scale (ha : 0 < a) (h₁ : a ≤ 1) (r : ℕ) :
    a * (2*((r * depth a : ℕ):ℝ)+1)^4 ≤
      (4*(r:ℝ)+1)^4 * a ^ ((4:ℝ)/5) := by
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (side_bound ha h₁ r) 4) ha.le).trans ?_
  rw [mul_pow,← depth_power ha]
  exact le_of_eq (by ring)

theorem far_scale (ha : 0 < a) (h₁ : a ≤ 1) (hd : (n:ℝ)*a ≤ d) :
    a * ((n:ℝ)^4 * a^8) ≤ d^4 * a ^ ((4:ℝ)/5) := by
  have he : a^5 ≤ a ^ ((4:ℝ)/5) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ha h₁ (by norm_num)
  rw [show a * ((n:ℝ)^4 * a^8) = ((n:ℝ)*a)^4 * a^5 by ring]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hd 4) he (by positivity) (by positivity)

#print axioms XuGap.SeaGeometry.depth
#print axioms XuGap.SeaGeometry.depth_pos
#print axioms XuGap.SeaGeometry.side_bound
#print axioms XuGap.SeaGeometry.depth_power
#print axioms XuGap.SeaGeometry.near_scale
#print axioms XuGap.SeaGeometry.far_scale

end XuGap.SeaGeometry
