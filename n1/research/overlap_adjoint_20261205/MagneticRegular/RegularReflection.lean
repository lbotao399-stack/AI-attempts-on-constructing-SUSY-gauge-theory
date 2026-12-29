import RegularOrthogonal

/-!
# The cutoff Green defect is the exact overlap square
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

omit [NeZero n] in
theorem pair_reflect (F : Op n)
    (p : ∀ v, ((occupied F).orthogonalProjection v : Fields n) = onFields F v)
    (v : Fields n) :
    (physicalPlus n).reflection ((occupied F).reflection v) =
      (bandDirac F v + bandDirac F v) - v := by
  rw [band_action,←map_add,Submodule.reflection_apply v,p]
  have t : (physicalPlus n).reflection v = plusProjection n v + plusProjection n v - v := by
    rw [Submodule.reflection_apply,two_smul]
    rfl
  have q := (physicalPlus n).reflection.map_sub
    (onFields F v - (v - plusProjection n v) + (onFields F v - (v - plusProjection n v)))
    ((physicalPlus n).reflection v)
  rw [Submodule.reflection_reflection] at q
  rw [←q,t,two_smul]
  congr 1
  abel

omit [NeZero n] in
theorem pair_green (F : Op n)
    (p : ∀ v, ((occupied F).orthogonalProjection v : Fields n) = onFields F v)
    (v w : Fields n) :
    ⟪v,bandDirac F w⟫_ℂ + ⟪bandDirac F v,w⟫_ℂ =
      2*⟪bandDirac F v,bandDirac F w⟫_ℂ := by
  have t := (physicalPlus n).reflection.inner_map_map
    ((occupied F).reflection v) ((occupied F).reflection w)
  rw [pair_reflect F p,pair_reflect F p,LinearIsometryEquiv.inner_map_map] at t
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right] at t
  linear_combination -t / 2

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pair_reflect
#print axioms XuGap.MagneticGrid.pair_green
