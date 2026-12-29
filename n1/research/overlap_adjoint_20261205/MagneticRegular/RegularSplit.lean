import RegularWeakGraph

/-!
# Kernel, projected core and necessary range condition for the distributional derivative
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

theorem weak_graph_zero : weakGraph s X 0 ↔ X ∈ continuumSpace s := by
  rw [←weak_iff_fixed]
  constructor
  · intro h f a p
    have z := h ⟨f,a,p⟩
    rw [inner_zero_left,add_zero] at z
    exact z
  intro h v
  rw [inner_zero_left,add_zero]
  exact h _ v.property.1 v.property.2

theorem weak_graph_range (h : weakGraph s X Y) : Y ∈ (continuumSpace s)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro z p
  obtain ⟨v,t,q⟩ := fixed_in_tests p
  have a := h v
  rwa [q,t,inner_zero_right,zero_add] at a

theorem weak_graph_fibre {W : CellSpace} (h : weakGraph s X Y) (k : weakGraph s W Y) :
    X-W ∈ continuumSpace s := by
  apply weak_graph_zero.mp
  intro v
  rw [inner_sub_left,inner_zero_left,add_zero,sub_eq_zero]
  exact add_right_cancel ((h v).trans (k v).symm)

theorem test_cut (s : Selection) (v : twistedTests) :
    limitingProjection s (testDirac s.ε v) = 0 ∧
      ‖testColumn v-limitingProjection s (testColumn v)‖ ≤ 96/s.ε * ‖testDirac s.ε v‖ :=
  continuum_test s (regular_two v.property.1) v.property.2

theorem project_perp (s : Selection) (X : CellSpace) :
    X-limitingProjection s X ∈ (continuumSpace s)ᗮ := by
  rw [mem_orthogonal]
  intro y p
  rw [inner_sub_right,←limit_inner,show limitingProjection s y = y from fixed_iff.mp p,sub_self]

theorem project_zero (h : X ∈ (continuumSpace s)ᗮ) :
    limitingProjection s X = 0 := by
  have p := (mem_orthogonal _ _).mp h _ (fixed_iff.mpr (limit_fixed s X))
  have t := limit_inner s (limitingProjection s X) X
  rw [limit_fixed,p] at t
  exact inner_self_eq_zero.mp t.symm

theorem project_test (s : Selection) (v : twistedTests) :
    ∃ w : twistedTests, testColumn w ∈ (continuumSpace s)ᗮ ∧
      testDirac s.ε w = testDirac s.ε v := by
  obtain ⟨u,t,q⟩ := fixed_in_tests (s:=s) (X:=limitingProjection s (testColumn v))
    (fixed_iff.mpr (limit_fixed s _))
  exact ⟨v-u,by rw [map_sub,t];exact project_perp s _,by rw [map_sub,q,sub_zero]⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.weak_graph_zero
#print axioms XuGap.MagneticGrid.weak_graph_range
#print axioms XuGap.MagneticGrid.weak_graph_fibre
#print axioms XuGap.MagneticGrid.test_cut
#print axioms XuGap.MagneticGrid.project_perp
#print axioms XuGap.MagneticGrid.project_zero
#print axioms XuGap.MagneticGrid.project_test
