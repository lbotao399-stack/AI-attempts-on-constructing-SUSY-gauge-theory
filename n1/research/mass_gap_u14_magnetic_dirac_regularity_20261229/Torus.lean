import XuGap.NativeGridHaar947
import XuGap.NativePTransitions947
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Transport the literal half-open cube to four circles and back
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability


open XuGap.NativeGridHaar947

abbrev T4 := UnitAddTorus (Fin 4)

def wrap (x : Vec) : T4 := fun i => (x i : UnitAddCircle)

def unwrap (t : T4) : Vec := fun i => (AddCircle.measurableEquivIco (1:ℝ) 0 (t i)).val

theorem wrap_continuous : Continuous wrap :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)

theorem wrap_preserves : MeasurePreserving wrap unitMeasure volume := by
  rw [unitMeasure_pi]
  exact measurePreserving_pi (fun _ : Fin 4 => intervalMeasure)
    (fun _ => AddCircle.haarAddCircle) (f:=fun _ (x:ℝ) => (x:UnitAddCircle))
    (fun _ => interval_to_haar)

theorem unwrap_measurable : Measurable unwrap :=
  measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (1:ℝ) 0).measurable.comp (measurable_pi_apply i))

theorem wrap_unwrap (t : T4) : wrap (unwrap t) = t := by
  funext i
  exact (AddCircle.measurableEquivIco (1:ℝ) 0).symm_apply_apply (t i)

theorem unwrap_wrap : unwrap ∘ wrap =ᵐ[unitMeasure] id := by
  have a : MeasurableSet unitCell := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  filter_upwards [ae_restrict_mem a] with x hx
  funext i
  have h : x i ∈ Set.Ico (0:ℝ) (0+1) := by
    rw [zero_add]
    exact hx i (Set.mem_univ _)
  exact congrArg Subtype.val
    ((AddCircle.measurableEquivIco (1:ℝ) 0).apply_symm_apply ⟨x i,h⟩)

theorem unwrap_preserves : MeasurePreserving unwrap volume unitMeasure := by
  refine ⟨unwrap_measurable,?_⟩
  rw [←wrap_preserves.map_eq,Measure.map_map unwrap_measurable wrap_preserves.measurable,
    Measure.map_congr unwrap_wrap,Measure.map_id]

#print axioms XuGap.MagneticGrid.Regularity.T4
#print axioms XuGap.MagneticGrid.Regularity.wrap
#print axioms XuGap.MagneticGrid.Regularity.unwrap
#print axioms XuGap.MagneticGrid.Regularity.wrap_continuous
#print axioms XuGap.MagneticGrid.Regularity.wrap_preserves
#print axioms XuGap.MagneticGrid.Regularity.unwrap_measurable
#print axioms XuGap.MagneticGrid.Regularity.wrap_unwrap
#print axioms XuGap.MagneticGrid.Regularity.unwrap_wrap
#print axioms XuGap.MagneticGrid.Regularity.unwrap_preserves

end XuGap.MagneticGrid.Regularity
