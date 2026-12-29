import RegularClosure

/-!
# Unique Green operator on the orthogonal complement and its norm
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

theorem reduced_unique {W : CellSpace} (a : X ∈ (continuumSpace s)ᗮ)
    (b : W ∈ (continuumSpace s)ᗮ) (c : weakGraph s X Y) (d : weakGraph s W Y) : X = W := by
  have p := weak_graph_fibre c d
  apply sub_eq_zero.mp
  exact inner_self_eq_zero.mp ((mem_orthogonal _ _).mp (sub_mem a b) _ p)

def reducedSolve (s : Selection) (Y : (continuumSpace s)ᗮ) : (continuumSpace s)ᗮ :=
  ⟨(reduced_solution Y.property).choose,(reduced_solution Y.property).choose_spec.1⟩

theorem reduced_solves (s : Selection) (Y : (continuumSpace s)ᗮ) :
    weakGraph s (reducedSolve s Y) Y :=
  (reduced_solution Y.property).choose_spec.2.1

def reducedMap (s : Selection) : (continuumSpace s)ᗮ →ₗ[ℂ] (continuumSpace s)ᗮ where
  toFun := reducedSolve s
  map_add' x y := by
    apply Subtype.ext
    apply reduced_unique (reducedSolve s (x+y)).property (reducedSolve s x+reducedSolve s y).property
      (reduced_solves s (x+y))
    intro v
    rw [Submodule.coe_add,Submodule.coe_add,inner_add_left,inner_add_left,add_add_add_comm,
      reduced_solves s x v,reduced_solves s y v,add_zero]
  map_smul' z x := by
    rw [RingHom.id_apply]
    apply Subtype.ext
    apply reduced_unique (reducedSolve s (z • x)).property (z • reducedSolve s x).property
      (reduced_solves s (z • x))
    intro v
    rw [Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,inner_smul_left,
      inner_smul_left,←mul_add,reduced_solves s x v,mul_zero]

theorem reducedMap_bound (s : Selection) (Y : (continuumSpace s)ᗮ) :
    ‖reducedMap s Y‖ ≤ 96/s.ε*‖Y‖ := by
  have h := maximal_estimate (reduced_solves s Y)
  rw [project_zero (reducedSolve s Y).property,sub_zero] at h
  exact h

def reducedGreen (s : Selection) : (continuumSpace s)ᗮ →L[ℂ] (continuumSpace s)ᗮ :=
  (reducedMap s).mkContinuous _ (reducedMap_bound s)

theorem green_norm (s : Selection) : ‖reducedGreen s‖ ≤ 96/s.ε := by
  have t := s.shift.1
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (reducedMap_bound s)

theorem green_iff (x y : (continuumSpace s)ᗮ) :
    weakGraph s x y ↔ x = reducedGreen s y :=
  ⟨fun h => Subtype.ext (reduced_unique x.property (reducedSolve s y).property h
    (reduced_solves s y)),by rintro rfl;exact reduced_solves s y⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.reduced_unique
#print axioms XuGap.MagneticGrid.reduced_solves
#print axioms XuGap.MagneticGrid.reducedMap_bound
#print axioms XuGap.MagneticGrid.green_norm
#print axioms XuGap.MagneticGrid.green_iff
