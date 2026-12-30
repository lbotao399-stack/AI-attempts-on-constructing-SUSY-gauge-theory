import Regularity.GreenOperator
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Resolvent on the orthogonal complement by a strict contraction
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)
open Submodule
variable {s : Selection} {X Y U V : CellSpace} {u v : Vec → Fiber}


open scoped NNReal
variable {z : ℂ}

def iteration (s : Selection) (z : ℂ) (Y X : CellSpace) : CellSpace :=
  greenMap s Y + z • greenMap s X

def ratio (s : Selection) (z : ℂ) : ℝ≥0 :=
  ⟨‖z‖*(s.ε/96)⁻¹,by have t := s.shift.1; positivity⟩

theorem strict_iteration (b : ‖z‖ < s.ε/96) (Y : CellSpace) :
    ContractingWith (ratio s z) (iteration s z Y) := by
  have t := s.shift.1
  constructor
  · change ‖z‖*(s.ε/96)⁻¹ < 1
    rw [←div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
    exact b
  apply LipschitzWith.of_dist_le_mul
  intro X V
  rw [dist_eq_norm,dist_eq_norm,iteration,iteration,add_sub_add_left_eq_sub,
    ←smul_sub,←map_sub,norm_smul]
  change _ ≤ ‖z‖*(s.ε/96)⁻¹ * ‖X-V‖
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (inverse_bound _ _) (norm_nonneg _)

def regularValue (b : ‖z‖ < s.ε/96) (Y : CellSpace) :=
  ContractingWith.fixedPoint _ (strict_iteration b Y)

theorem regular_fixed (b : ‖z‖ < s.ε/96) (Y : CellSpace) :
    regularValue b Y = greenMap s Y + z • greenMap s (regularValue b Y) :=
  (strict_iteration b Y).fixedPoint_isFixedPt.eq.symm

theorem regular_perp (b : ‖z‖ < s.ε/96) (Y : CellSpace) :
    regularValue b Y ∈ (continuumSpace s)ᗮ := by
  rw [regular_fixed b Y]
  exact Submodule.add_mem _ (green_perp _ _) (Submodule.smul_mem _ _ (green_perp _ _))

theorem regular_right (b : ‖z‖ < s.ε/96) (Y : CellSpace) :
    distribution s (regularValue b Y) (complementMap s Y + z • regularValue b Y) := by
  have h := (green_right s Y).add ((green_right s (regularValue b Y)).smul z)
  rw [←regular_fixed b Y,complement_fixes (regular_perp b Y)] at h
  exact h

#print axioms XuGap.MagneticGrid.Regularity.iteration
#print axioms XuGap.MagneticGrid.Regularity.ratio
#print axioms XuGap.MagneticGrid.Regularity.strict_iteration
#print axioms XuGap.MagneticGrid.Regularity.regularValue
#print axioms XuGap.MagneticGrid.Regularity.regular_fixed
#print axioms XuGap.MagneticGrid.Regularity.regular_perp
#print axioms XuGap.MagneticGrid.Regularity.regular_right

end XuGap.MagneticGrid.Regularity
