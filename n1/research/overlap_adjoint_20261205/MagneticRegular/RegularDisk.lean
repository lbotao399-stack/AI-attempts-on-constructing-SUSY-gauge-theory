import RegularResolvent

/-!
# Every nonzero point in the stated disk has a unique inverse on the whole magnetic cell
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}
open Module Submodule
variable {s : Selection} {X Y Z : CellSpace}
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n : ℕ} [NeZero n] {A : Config n} {B : ℝ}

theorem punctured_null {z : ℂ} (a : z ≠ 0) (b : ‖z‖ < s.ε/96)
    (q : weakGraph s X (z • X)) : X = 0 := by
  have k := (continuumSpace s)ᗮ.smul_mem z⁻¹ (weak_graph_range q)
  rw [inv_smul_smul₀ a] at k
  have t := maximal_gap q k
  rw [norm_smul] at t
  by_contra h
  exact not_lt_of_ge t (mul_lt_mul_of_pos_right b (norm_pos_iff.mpr h))

theorem punctured_unique {z : ℂ} (a : z ≠ 0) (b : ‖z‖ < s.ε/96)
    (p : weakGraph s X (Y + z • X)) (q : weakGraph s Z (Y + z • Z)) : X = Z := by
  have h := graph_difference p q
  rw [add_sub_add_left_eq_sub,←smul_sub] at h
  exact sub_eq_zero.mp (punctured_null a b h)

theorem punctured_inverse {z : ℂ} (a : z ≠ 0) (b : ‖z‖ < s.ε/96) (Y : CellSpace) :
    ∃! X : CellSpace, weakGraph s X (Y + z • X) := by
  obtain ⟨x,u⟩ := reduced_shift z b ⟨_,project_perp s Y⟩
  have k : limitingProjection s Y ∈ continuumSpace s := fixed_iff.mpr (limit_fixed s _)
  have h := graph_fixed_add ((continuumSpace s).smul_mem (-z⁻¹) k) u
  let X := (x : CellSpace) + (-z⁻¹) • limitingProjection s Y
  have e : Y + z • X = Y-limitingProjection s Y+z • (x:CellSpace) := by
    dsimp only [X]
    rw [smul_add,neg_smul,smul_neg,smul_inv_smul₀ a]
    abel
  have t : weakGraph s X (Y + z • X) := by rw [e];exact h
  exact ⟨X,t,fun _ p => punctured_unique a b p t⟩

theorem pole_identity {z : ℂ} (q : weakGraph s X (Y+z • X)) :
    limitingProjection s Y + z • limitingProjection s X = 0 := by
  rw [←map_smul,←map_add]
  exact project_zero (weak_graph_range q)

theorem pole_remainder {z : ℂ} (q : weakGraph s X (Y+z • X)) :
    (s.ε/96-‖z‖)*‖X-limitingProjection s X‖ ≤ ‖Y-limitingProjection s Y‖ := by
  have h := graph_difference q (weak_graph_zero.mpr
    (show limitingProjection s X ∈ continuumSpace s from fixed_iff.mpr (limit_fixed s _)))
  rw [sub_zero] at h
  apply shifted_floor z (project_perp s X)
  rw [smul_sub,sub_add_sub_comm,pole_identity q,sub_zero]
  exact h

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.punctured_null
#print axioms XuGap.MagneticGrid.punctured_unique
#print axioms XuGap.MagneticGrid.punctured_inverse
#print axioms XuGap.MagneticGrid.pole_identity
#print axioms XuGap.MagneticGrid.pole_remainder
