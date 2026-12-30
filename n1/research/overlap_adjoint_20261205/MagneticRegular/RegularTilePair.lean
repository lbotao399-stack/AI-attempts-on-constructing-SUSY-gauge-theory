import RegularLift
import RegularPairing

/-!
# The unit-cell pairing with a single translated test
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

theorem pull_inner (k : Shift) (u f : Vec → Fiber) (x : Vec) :
    ⟪fiberAct (twistRead k x) (u x),f (shiftVec k x)⟫_ℂ =
      ⟪u x,colorPull k f x⟫_ℂ := by
  rw [←(fiberAct (twistRead k x)).inner_map_map (u x) (colorPull k f x),pull_value]

theorem tile_pair (k : Shift) (u f : Vec → Fiber) :
    (∫ x in coverTile k, ⟪seamExtension u x,f x⟫_ℂ) =
    ∫ x, ⟪u x,colorPull k f x⟫_ℂ ∂unitMeasure := by
  obtain ⟨a,b⟩ := translate_measure k
  rw [←a.setIntegral_preimage_emb b,tile_preimage]
  apply integral_congr_ae
  filter_upwards [translated_base k u] with x t
  rw [t,pull_inner]

theorem compact_pair (X : CellSpace) (a : Continuous f) :
    Integrable (fun y => ⟪X y,f y⟫_ℂ) unitMeasure := by
  have h := L2.integrable_inner (𝕜:=ℂ) X (physicalField a)
  refine h.congr ?_
  filter_upwards [field_eval a] with x t
  rw [t]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pull_inner
#print axioms XuGap.MagneticGrid.tile_pair
#print axioms XuGap.MagneticGrid.compact_pair
