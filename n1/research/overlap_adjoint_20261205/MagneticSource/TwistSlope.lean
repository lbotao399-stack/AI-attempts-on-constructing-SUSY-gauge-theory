import TwistDet

/-!
# Uniform source bounds on the two blocks of the vacuum graph
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis Slot)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix Module Submodule
variable {U : Config n} {D B C W r : ℝ} {d : Band U B}
variable {m : ℕ} {Z : Reading d m}

structure FlatControl (d : Band U B) (D : ℝ) : Prop where
  floor : VacuumFloor d
  positive : 0 ≤ D
  site : ∀ u : Fields n, ∀ x, ‖u x‖ ≤ (2*pointCost D)*‖bandDirac d.F u‖

theorem flat_control (a : flatLate B C n) (t : pathPrice C)
    (q : U ∈ patch 1 ((n:ℝ)⁻¹^2)) (p : 0 ≤ D) (h : loops (seam U) (D*(n:ℝ)⁻¹^2))
    (d : Band U B) : FlatControl d D :=
  ⟨flat_gap a t q d,p,flat_point a t q p h d⟩

theorem flat_slope (r : FlatControl d D) (T : BandSlope d) (v : Fields n) (x : Site n) :
    ‖T.X v x‖ ≤ (2*pointCost D)*‖v‖ ∧
      ‖LinearMap.adjoint T.X v x‖ ≤ (2*pointCost D)*‖v‖ := by
  have u : 0 ≤ 2*pointCost D := mul_nonneg (by norm_num) (pointCost_pos r.positive).le
  exact ⟨(r.site _ x).trans (mul_le_mul_of_nonneg_left (slope_dirac d T v).1 u),
    (r.site _ x).trans (mul_le_mul_of_nonneg_left (slope_dirac d T v).2 u)⟩

theorem flat_birth (r : FlatControl d D) (T : BandSlope d) (z : Fields n) :
    ‖birth d T z‖ ≤ letterCost d.A (2*pointCost D)*slotSum z := by
  have a := letterCost_one d.ha ((mul_pos (by norm_num : (0:ℝ)<2) (pointCost_pos r.positive))).le
  apply self_inner_test _ (mul_nonneg (zero_le_one.trans a) (slotSum_nonneg z))
  rw [birth_star]
  let v := birth d T z
  have b (i : Slot n) : ‖flatten n (v-LinearMap.adjoint T.X v) i‖ ≤
      (1+2*pointCost D)*‖v‖ := by
    rw [map_sub,Pi.sub_apply,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (slot_field _ _)
      ((slot_site _ _).trans (flat_slope r T v i.1).2))
  exact (slot_bound z _ (unoccupied_slot d _ b)).trans_eq (by unfold letterCost v; ring)

theorem flat_removal (r : FlatControl d D) (T : BandSlope d) (z : Fields n) :
    ‖removal d T z‖ ≤ letterCost d.A (2*pointCost D)*slotSum z := by
  have c := (mul_pos (by norm_num : (0:ℝ)<2) (pointCost_pos r.positive))
  have a := letterCost_one d.ha c.le
  apply self_inner_test _ (mul_nonneg (zero_le_one.trans a) (slotSum_nonneg z))
  rw [removal_star]
  let v := removal d T z
  have b (i : Slot n) : ‖flatten n (v+T.X v) i‖ ≤ (1+2*pointCost D)*‖v‖ := by
    rw [map_add,Pi.add_apply,add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (slot_field _ _)
      ((slot_site _ _).trans (flat_slope r T v i.1).1))
  refine (slot_bound z _ (occupied_slot d _ b)).trans ?_
  change _ ≤ _*‖v‖
  unfold letterCost
  linarith only [show 0 ≤ (1+2*pointCost D)*slotSum z*‖v‖ by
    have := slotSum_nonneg z
    positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_control
#print axioms XuGap.MagneticGrid.flat_slope
#print axioms XuGap.MagneticGrid.flat_birth
#print axioms XuGap.MagneticGrid.flat_removal
