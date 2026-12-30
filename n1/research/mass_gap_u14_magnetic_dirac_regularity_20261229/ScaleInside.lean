import Regularity.ScaleWeight
import Regularity.RadialRegion

/-!
# The weighted radius stays bounded from below across the unit cell
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


variable {z q : ℝ} (p : 0 < z) (m : z ≤ 1)

theorem anchor_small (z : ℝ) : anchor z ≤ 1 := by
  have b : 1 ≤ 16 + soft z := by unfold soft; nlinarith [sq_nonneg z]
  exact inv_le_one_of_one_le₀ b

theorem scale_outside (h : 0 < z) (N : ℕ) {a x : Vec} (d : 16 ≤ radSq a x) :
    weight a (soft z) (anchor z) N x ≤ 1 := by
  simpa only [show (4:ℝ)^2 = 16 by norm_num,anchor] using weight_out (R:=4)
    (soft_pos h) (Nat.cast_nonneg (α:=ℝ) N)
    (show x ∉ region a 4 by unfold region; simp only [Set.mem_setOf_eq]; linarith)

include p m

theorem factor_large (b : z ≤ q) : 1 + (2*q)⁻¹ ≤ 2*factor z q := by
  have a := p.trans_le b
  have h := anchor_pos z
  have g := soft_pos p
  have s := (soft_le p m).trans b
  have t : 1+(2*q)⁻¹ ≤ 1+(q+soft z)⁻¹ := add_le_add_left
    (inv_anti₀ (by positivity) (by linarith)) _
  refine t.trans ?_
  rw [factor,←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by linarith [anchor_small z]) (by positivity)

theorem scale_inside {a x : Vec} (b : z ≤ radSq a x) (h : radSq a x ≤ 4)
    {N : ℕ} (n : 1 ≤ N) : 1/4 ≤ radSq a x * (weight a (soft z) (anchor z) N x)^2 := by
  have t := p.trans_le b
  have c := soft_pos p
  have w : 1 ≤ factor z (radSq a x) := (one_le_div
      (add_pos zero_lt_one (anchor_pos z))).mpr
    (add_le_add_left (inv_anti₀ (by positivity) (by linarith)) _)
  have e := factor_large p m b
  rw [factor_pow a x p]
  have i : (1 + (2*radSq a x)⁻¹)^2 ≤ (2*(factor z (radSq a x))^N)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    exact e.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ w (by omega : N ≠ 0)) (by norm_num))
  have f : 1 ≤ radSq a x * (1 + (2*radSq a x)⁻¹)^2 := by
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_pos t 3]
  nlinarith only [mul_le_mul_of_nonneg_left i t.le,f]

#print axioms XuGap.MagneticGrid.Regularity.anchor_small
#print axioms XuGap.MagneticGrid.Regularity.scale_outside
#print axioms XuGap.MagneticGrid.Regularity.factor_large
#print axioms XuGap.MagneticGrid.Regularity.scale_inside

end XuGap.MagneticGrid.Regularity
