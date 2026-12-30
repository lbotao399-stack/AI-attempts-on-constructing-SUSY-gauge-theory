import Regularity.RadialWeight

/-!
# One convex weight for all radii below the cell scale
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


def soft (z : ℝ) : ℝ := z^2/4

def anchor (z : ℝ) : ℝ := (16+soft z)⁻¹

def amplitude (z : ℝ) (N : ℕ) : ℝ := (5 / z^2)^N

def factor (z q : ℝ) := (1 + (q+soft z)⁻¹) / (1 + anchor z)

variable {z q : ℝ} (hz : 0 < z) (m : z ≤ 1)

theorem soft_pos (h : 0 < z) : 0 < soft z := by unfold soft; positivity

theorem anchor_pos (z : ℝ) : 0 < anchor z := by unfold anchor soft; positivity

theorem amplitude_pos (h : 0 < z) (N : ℕ) : 0 < amplitude z N := by unfold amplitude; positivity

theorem factor_pow (a x : Vec) (p : 0 < z) (N : ℕ) :
    weight a (soft z) (anchor z) N x = (factor z (radSq a x))^N := by
  rw [weight,Real.exp_nat_mul,Real.exp_sub,Real.exp_log (log_arg a (soft_pos p) x),
    Real.exp_log (add_pos zero_lt_one (anchor_pos _))]
  rfl

include hz m

theorem soft_le : soft z ≤ z := by
  unfold soft
  nlinarith

theorem scale_bound (h : 0 ≤ q) : factor z q ≤ 5/z^2 := by
  have p := soft_pos hz
  have a := anchor_pos z
  have t : (q+soft z)⁻¹ ≤ (soft z)⁻¹ :=
    inv_anti₀ p (le_add_of_nonneg_left h)
  refine (div_le_self (by positivity) (le_add_of_nonneg_right a.le)).trans ?_
  refine (add_le_add_left t _).trans ?_
  unfold soft
  field_simp
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem weight_bound (a x : Vec) (N : ℕ) :
    weight a (soft z) (anchor z) N x ≤ amplitude z N := by
  rw [factor_pow a x hz,amplitude]
  have t := rad_plus a (soft_pos hz) x
  have b := anchor_pos z
  exact pow_le_pow_left₀ (by unfold factor; positivity) (scale_bound hz m (rad_nonneg a x)) _

#print axioms XuGap.MagneticGrid.Regularity.soft
#print axioms XuGap.MagneticGrid.Regularity.anchor
#print axioms XuGap.MagneticGrid.Regularity.amplitude
#print axioms XuGap.MagneticGrid.Regularity.factor
#print axioms XuGap.MagneticGrid.Regularity.soft_pos
#print axioms XuGap.MagneticGrid.Regularity.anchor_pos
#print axioms XuGap.MagneticGrid.Regularity.amplitude_pos
#print axioms XuGap.MagneticGrid.Regularity.factor_pow
#print axioms XuGap.MagneticGrid.Regularity.soft_le
#print axioms XuGap.MagneticGrid.Regularity.scale_bound
#print axioms XuGap.MagneticGrid.Regularity.weight_bound

end XuGap.MagneticGrid.Regularity
