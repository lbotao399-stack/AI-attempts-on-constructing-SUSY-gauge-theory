import Regularity.Puncture

/-!
# Bounded regular part and the right inverse of the shifted closed Dirac equation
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

theorem regular_estimate (b : ‖z‖ < s.ε/96) (Y : CellSpace) :
    ‖regularValue b Y‖ ≤ (s.ε/96-‖z‖)⁻¹ * ‖Y‖ := by
  have t := (regular_right b Y).bound
  rw [←complement_eq,complement_fixes (regular_perp b Y)] at t
  have h := t.trans (norm_add_le _ _)
  rw [norm_smul] at h
  rw [←div_eq_inv_mul,le_div_iff₀ (sub_pos.mpr b)]
  linarith only [h,(perpendicular_norm s Y).1]

def regularLinear (b : ‖z‖ < s.ε/96) : CellSpace →ₗ[ℂ] CellSpace where
  toFun := regularValue b
  map_add' U V := by
    symm
    apply (strict_iteration b (U+V)).fixedPoint_unique
    rw [Function.IsFixedPt,iteration,map_add,map_add,smul_add,add_add_add_comm]
    exact congrArg₂ (·+·) (regular_fixed b U).symm (regular_fixed b V).symm
  map_smul' c U := by
    rw [RingHom.id_apply]
    symm
    apply (strict_iteration b (c • U)).fixedPoint_unique
    rw [Function.IsFixedPt,iteration,map_smul,map_smul,smul_comm z c,←smul_add]
    exact congrArg (c • ·) (regular_fixed b U).symm

def regularMap (b : ‖z‖ < s.ε/96) :=
  (regularLinear b).mkContinuous (s.ε/96-‖z‖)⁻¹ (regular_estimate b)

theorem regular_norm (b : ‖z‖ < s.ε/96) :
    ‖regularMap b‖ ≤ (s.ε/96-‖z‖)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (sub_pos.mpr b).le) (regular_estimate b)

def resolventMap (b : ‖z‖ < s.ε/96) :=
  z⁻¹ • limitingProjection s - regularMap b

theorem resolvent_right (b : ‖z‖ < s.ε/96) (d : z ≠ 0) (Y : CellSpace) :
    distribution s (resolventMap b Y) (z • resolventMap b Y - Y) := by
  have h := ((distribution_zero.mpr (projected_kernel s Y)).smul z⁻¹).sub (regular_right b Y)
  rw [smul_zero,complement_eq] at h
  change distribution s (z⁻¹ • limitingProjection s Y - regularValue b Y)
    (z • (z⁻¹ • limitingProjection s Y - regularValue b Y) - Y)
  rw [smul_sub,smul_inv_smul₀ d]
  rw [show limitingProjection s Y - z • regularValue b Y - Y =
    0 - (Y - limitingProjection s Y + z • regularValue b Y) by abel]
  exact h

#print axioms XuGap.MagneticGrid.Regularity.regular_estimate
#print axioms XuGap.MagneticGrid.Regularity.regularLinear
#print axioms XuGap.MagneticGrid.Regularity.regularMap
#print axioms XuGap.MagneticGrid.Regularity.regular_norm
#print axioms XuGap.MagneticGrid.Regularity.resolventMap
#print axioms XuGap.MagneticGrid.Regularity.resolvent_right

end XuGap.MagneticGrid.Regularity
