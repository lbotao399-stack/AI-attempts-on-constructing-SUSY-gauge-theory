import Regularity.ScaleWeight

/-!
# Quantitative curvature on the support of the test field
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

include p m

theorem scale_numerator (b : z ≤ q) :
    q^2/2 ≤ q^2 - (soft z)^2 - soft z := by
  have s := soft_pos p
  have u := (soft_le p m).trans m
  have v : soft z ≤ q^2/4 := div_le_div_of_nonneg_right
    (pow_le_pow_left₀ p.le b 2) (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_left u s.le]

theorem scale_denominator (b : z ≤ q) (d : q ≤ 32) :
    ((q+soft z)*(q+soft z+1))^2 ≤ (68*q)^2 := by
  have a := p.trans_le b
  have s := soft_pos p
  have h := soft_le p m
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [show 68*q = (2*q)*34 by ring]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem curvature_floor {a x : Vec} (b : z ≤ radSq a x) (d : radSq a x ≤ 32) :
    1/4096 ≤ curvature a (soft z) x := by
  unfold curvature
  rw [le_div_iff₀ (pow_pos (rad_den a (soft_pos p) x) 2)]
  nlinarith only [scale_denominator p m b d,scale_numerator p m b,sq_nonneg (radSq a x)]

theorem scale_gain {a x : Vec} (b : z ≤ radSq a x) (d : radSq a x ≤ 32) :
    (1/4096) * radSq a x ≤ gainFn a (soft z) x :=
  mul_le_mul_of_nonneg_right (curvature_floor p m b d) (rad_nonneg _ _)

#print axioms XuGap.MagneticGrid.Regularity.scale_numerator
#print axioms XuGap.MagneticGrid.Regularity.scale_denominator
#print axioms XuGap.MagneticGrid.Regularity.curvature_floor
#print axioms XuGap.MagneticGrid.Regularity.scale_gain

end XuGap.MagneticGrid.Regularity
