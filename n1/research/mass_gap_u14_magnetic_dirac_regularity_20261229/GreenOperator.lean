import Regularity.ReducedInverse

/-!
# Two-sided identities and skew adjointness of the reduced Green operator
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


theorem green_perp (s : Selection) (Y : CellSpace) :
    greenMap s Y ∈ (continuumSpace s)ᗮ := (inverse_spec s Y).1

theorem green_right (s : Selection) (Y : CellSpace) :
    distribution s (greenMap s Y) (complementMap s Y) := (inverse_spec s Y).2.1

theorem green_left (h : distribution s X Y) :
    greenMap s Y = complementMap s X := by
  have g := green_right s Y
  rw [complement_fixes h.perp] at g
  exact g.unique h.reduced (green_perp _ _) (reduced_perp _ _)

theorem green_norm (s : Selection) : ‖greenMap s‖ ≤ (s.ε/96)⁻¹ := by
  have t := s.shift.1
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (inverse_bound s)

theorem complement_inner_left (h : X ∈ (continuumSpace s)ᗮ) (Y : CellSpace) :
    ⟪X,complementMap s Y⟫_ℂ = ⟪X,Y⟫_ℂ := by
  rw [complement_eq,inner_sub_right,(Submodule.mem_orthogonal' _ _).mp h _ (projected_kernel _ _),
    sub_zero]

theorem green_skew (s : Selection) (X Y : CellSpace) :
    ⟪greenMap s X,Y⟫_ℂ + ⟪X,greenMap s Y⟫_ℂ = 0 := by
  have h := (green_right s X).green (green_right s Y)
  rw [complement_inner_left (green_perp _ _),complement_eq,inner_sub_left,
    (Submodule.mem_orthogonal _ _).mp (green_perp _ _) _ (projected_kernel _ _),sub_zero] at h
  exact h

theorem green_zero : greenMap s X = 0 ↔ X ∈ continuumSpace s := by
  constructor
  · intro e
    have h := green_right s X
    rw [e] at h
    exact fixed_iff.mpr (sub_eq_zero.mp
      (show X-limitingProjection s X = 0 from h.single (distribution_zero.mpr
        (Submodule.zero_mem _)))).symm
  intro t
  have h := green_right s X
  rw [complement_eq,fixed_iff.mp t,sub_self] at h
  exact h.unique (distribution_zero.mpr (Submodule.zero_mem _)) (green_perp _ _)
    (Submodule.zero_mem _)

#print axioms XuGap.MagneticGrid.Regularity.green_perp
#print axioms XuGap.MagneticGrid.Regularity.green_right
#print axioms XuGap.MagneticGrid.Regularity.green_left
#print axioms XuGap.MagneticGrid.Regularity.green_norm
#print axioms XuGap.MagneticGrid.Regularity.complement_inner_left
#print axioms XuGap.MagneticGrid.Regularity.green_skew
#print axioms XuGap.MagneticGrid.Regularity.green_zero

end XuGap.MagneticGrid.Regularity
