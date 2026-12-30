import Regularity.Fredholm

/-!
# Construct the reduced inverse as a bounded linear map on the whole Hilbert space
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


def complementMap (s : Selection) : CellSpace →L[ℂ] CellSpace :=
  ContinuousLinearMap.id ℂ CellSpace - limitingProjection s

theorem complement_eq (s : Selection) (X : CellSpace) :
    complementMap s X = X - limitingProjection s X := rfl

theorem complement_fixes (b : X ∈ (continuumSpace s)ᗮ) :
    complementMap s X = X := by
  have q : ⟪limitingProjection s X,X⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp b _ (projected_kernel s X)
  have t := limit_inner s (limitingProjection s X) X
  rw [limit_fixed,q] at t
  rw [complement_eq,inner_self_eq_zero.mp t.symm,sub_zero]

theorem perpendicular_norm (s : Selection) (X : CellSpace) :
    ‖complementMap s X‖ ≤ ‖X‖ ∧ ‖limitingProjection s X‖ ≤ ‖X‖ := by
  let Y := limitingProjection s X
  have e : ⟪X-Y,Y⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (reduced_perp s X) _ (projected_kernel s X)
  have t := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e
  rw [sub_add_cancel] at t
  change ‖X-Y‖ ≤ ‖X‖ ∧ ‖Y‖ ≤ ‖X‖
  constructor <;> nlinarith only [t,norm_nonneg X,sq_nonneg ‖Y‖,sq_nonneg ‖X-Y‖]

def inverseValue (s : Selection) (Y : CellSpace) : CellSpace :=
  (reduced_solution (reduced_perp s Y)).choose

theorem inverse_spec (s : Selection) (Y : CellSpace) :
    inverseValue s Y ∈ (continuumSpace s)ᗮ ∧
    distribution s (inverseValue s Y) (complementMap s Y) ∧
    s.ε/96 * ‖inverseValue s Y‖ ≤ ‖Y‖ := by
  obtain ⟨a,b,c⟩ := (reduced_solution (reduced_perp s Y)).choose_spec
  exact ⟨a,b.weak,c.trans (perpendicular_norm s Y).1⟩

def inverseLinear (s : Selection) : CellSpace →ₗ[ℂ] CellSpace where
  toFun := inverseValue s
  map_add' x y := by
    have h := (inverse_spec s (x+y)).2.1
    rw [map_add] at h
    exact h.unique ((inverse_spec s x).2.1.add (inverse_spec s y).2.1)
      (inverse_spec s _).1 (Submodule.add_mem _ (inverse_spec s x).1 (inverse_spec s y).1)
  map_smul' c x := by
    have h := (inverse_spec s (c • x)).2.1
    rw [map_smul] at h
    exact h.unique ((inverse_spec s x).2.1.smul c)
      (inverse_spec s _).1 (Submodule.smul_mem _ _ (inverse_spec s x).1)

theorem inverse_bound (s : Selection) (Y : CellSpace) :
    ‖inverseLinear s Y‖ ≤ (s.ε/96)⁻¹ * ‖Y‖ := by
  have q := s.shift.1
  rw [←div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
  exact (inverse_spec s Y).2.2

def greenMap (s : Selection) := (inverseLinear s).mkContinuous _ (inverse_bound s)

#print axioms XuGap.MagneticGrid.Regularity.complementMap
#print axioms XuGap.MagneticGrid.Regularity.complement_eq
#print axioms XuGap.MagneticGrid.Regularity.complement_fixes
#print axioms XuGap.MagneticGrid.Regularity.perpendicular_norm
#print axioms XuGap.MagneticGrid.Regularity.inverseValue
#print axioms XuGap.MagneticGrid.Regularity.inverse_spec
#print axioms XuGap.MagneticGrid.Regularity.inverseLinear
#print axioms XuGap.MagneticGrid.Regularity.inverse_bound
#print axioms XuGap.MagneticGrid.Regularity.greenMap

end XuGap.MagneticGrid.Regularity
