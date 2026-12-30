import RegularReflection

/-!
# Exact inverse-side coefficient in the Green defect for the same lattice and lift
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

theorem reg_reference_projection (r : gridRange s n) (v : Fields n) :
    ((occupied (referenceOccupied s n)).orthogonalProjection v : Fields n) =
      onFields (referenceOccupied s n) v := by
  have z := (band_graph (fineBand (reference_gauge r 1 zero_le_one).ne'
    (centerLoops_pos s).le (center_loops s n))).1 v
  rw [fine_graph] at z
  exact z

theorem reg_scaled_green (r : gridRange s n) (f g : Vec → Fiber) :
    ⟪cellLift n (sample n f),cellLift n (scaledDirac (referenceOccupied s n) g)⟫_ℂ +
    ⟪cellLift n (scaledDirac (referenceOccupied s n) f),cellLift n (sample n g)⟫_ℂ =
    (n:ℂ)⁻¹*⟪cellLift n (scaledDirac (referenceOccupied s n) f),
      cellLift n (scaledDirac (referenceOccupied s n) g)⟫_ℂ := by
  simp only [LinearIsometry.inner_map_map,scaledDirac,inner_smul_left,inner_smul_right,
    map_mul,map_ofNat,map_natCast]
  rw [←mul_add,pair_green _ (reg_reference_projection r)]
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  ring

theorem reg_graph_sequence (r : gridRange s n) (v : twistedTests) :
    Tendsto (fun j : ℕ => cellLift (n*3^j) (sample (n*3^j) v)) atTop (𝓝 (testColumn v)) ∧
    Tendsto (fun j : ℕ => cellLift (n*3^j)
      (scaledDirac (referenceOccupied s (n*3^j)) v)) atTop (𝓝 (testDirac s.ε v)) := by
  have a := regular_two v.property.1
  obtain ⟨L,_,u⟩ := sample_price (a.of_le (by norm_num))
  obtain ⟨R,_,b⟩ := strong_action s (referencePrice s) a v.property.2
  exact ⟨chain_test_limit n L (fun j => u (n*3^j)),chain_test_limit n R
    (fun j => b _ _ (reference_control (grid_product r (3^j))))⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.reg_reference_projection
#print axioms XuGap.MagneticGrid.reg_scaled_green
#print axioms XuGap.MagneticGrid.reg_graph_sequence
