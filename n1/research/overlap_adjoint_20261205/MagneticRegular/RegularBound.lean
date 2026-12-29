import RegularDisk

/-!
# Explicit bound for the full inverse with the zero-mode pole separated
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

theorem fixed_contract (s : Selection) (Y : CellSpace) : ‖limitingProjection s Y‖ ≤ ‖Y‖ := by
  let P := continuumSpace s
  have q : limitingProjection s Y ∈ P := fixed_iff.mpr (limit_fixed s Y)
  have t := (mem_orthogonal _ _).mp (project_perp s Y) _ q
  have k := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ t
  rw [add_sub_cancel] at k
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖Y-limitingProjection s Y‖]

theorem reduced_contract (s : Selection) (Y : CellSpace) :
    ‖Y-limitingProjection s Y‖ ≤ ‖Y‖ := by
  have q : limitingProjection s Y ∈ continuumSpace s := fixed_iff.mpr (limit_fixed s Y)
  have t := (mem_orthogonal _ _).mp (project_perp s Y) _ q
  have k := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ t
  rw [add_sub_cancel] at k
  apply le_of_sq_le_sq _ (norm_nonneg _)
  nlinarith [sq_nonneg ‖limitingProjection s Y‖]

theorem pole_bound {z : ℂ} (a : z ≠ 0) (b : ‖z‖ < s.ε/96)
    (q : weakGraph s X (Y+z • X)) :
    ‖X‖ ≤ (‖z‖⁻¹ + (s.ε/96-‖z‖)⁻¹)*‖Y‖ := by
  have t := congrArg norm (eq_neg_of_add_eq_zero_left (pole_identity q))
  rw [norm_neg,norm_smul] at t
  have l : ‖limitingProjection s X‖ ≤ ‖z‖⁻¹*‖Y‖ := by
    rw [le_inv_mul_iff₀ (norm_pos_iff.mpr a),←t]
    exact fixed_contract _ _
  have r : ‖X-limitingProjection s X‖ ≤ (s.ε/96-‖z‖)⁻¹*‖Y‖ :=
    (le_inv_mul_iff₀ (sub_pos.mpr b)).mpr ((pole_remainder q).trans (reduced_contract _ _))
  rw [add_mul]
  have w := norm_add_le (limitingProjection s X) (X-limitingProjection s X)
  rw [add_sub_cancel] at w
  exact w.trans (add_le_add l r)

theorem magnetic_disk (s : Selection) :
    finrank ℂ (LinearMap.range (modeMap s)) = 4 ∧
    (∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < s.ε/96 → ∀ Y : CellSpace,
      (∃! X, weakGraph s X (Y+z • X)) ∧
      (∀ X, weakGraph s X (Y+z • X) →
        ‖X‖ ≤ (‖z‖⁻¹ + (s.ε/96-‖z‖)⁻¹)*‖Y‖)) :=
  ⟨(smooth_four s).2,fun _ a b y => ⟨punctured_inverse (norm_pos_iff.mp a) b y,
      fun _ q => pole_bound (norm_pos_iff.mp a) b q⟩⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fixed_contract
#print axioms XuGap.MagneticGrid.reduced_contract
#print axioms XuGap.MagneticGrid.pole_bound
#print axioms XuGap.MagneticGrid.magnetic_disk
