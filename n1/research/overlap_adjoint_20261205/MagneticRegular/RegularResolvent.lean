import RegularReduced

/-!
# Resolvent on the reduced space throughout the open gap disk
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

theorem reduced_shift (z : ℂ) (h : ‖z‖ < s.ε/96) (Y : (continuumSpace s)ᗮ) :
    ∃ x : (continuumSpace s)ᗮ, weakGraph s x ((Y:CellSpace) + z • (x:CellSpace)) := by
  have t := s.shift.1
  let T : (continuumSpace s)ᗮ → (continuumSpace s)ᗮ := fun x =>
    reducedGreen s (Y+z • x)
  let c : NNReal := ⟨96/s.ε*‖z‖,by positivity⟩
  have u : ContractingWith c T := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · change 96/s.ε*‖z‖ < (1:ℝ)
      exact (mul_lt_mul_of_pos_left h (by positivity : 0 < 96/s.ε)).trans_eq
        (by field_simp)
    · unfold T
      rw [dist_eq_norm,dist_eq_norm,←map_sub,add_sub_add_left_eq_sub,←smul_sub]
      refine (reducedMap_bound s (z • (x-y))).trans_eq ?_
      rw [norm_smul,←mul_assoc]
      rfl
  let x := ContractingWith.fixedPoint T u
  exact ⟨x,(green_iff x (Y+z • x)).mpr (ContractingWith.fixedPoint_isFixedPt u).symm⟩

theorem shifted_floor (z : ℂ) (p : X ∈ (continuumSpace s)ᗮ)
    (h : weakGraph s X (Y+z • X)) : (s.ε/96-‖z‖)*‖X‖ ≤ ‖Y‖ := by
  have a := (maximal_gap h p).trans (norm_add_le _ _)
  rw [norm_smul] at a
  rwa [sub_mul,sub_le_iff_le_add]

theorem graph_difference {X' Y' : CellSpace}
    (a : weakGraph s X Y) (b : weakGraph s X' Y') :
    weakGraph s (X-X') (Y-Y') := by
  intro v
  rw [inner_sub_left,inner_sub_left,sub_add_sub_comm,a v,b v,sub_self]

theorem graph_fixed_add (p : Z ∈ continuumSpace s) (a : weakGraph s X Y) :
    weakGraph s (X+Z) Y := by
  intro v
  have c := weak_graph_zero.mpr p v
  rw [inner_zero_left,add_zero] at c
  rw [inner_add_left,c,add_zero,a v]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.reduced_shift
#print axioms XuGap.MagneticGrid.shifted_floor
#print axioms XuGap.MagneticGrid.graph_difference
#print axioms XuGap.MagneticGrid.graph_fixed_add
