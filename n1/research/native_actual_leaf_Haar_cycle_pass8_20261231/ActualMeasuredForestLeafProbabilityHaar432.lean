import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.MeasureTheory.Group.Integral
noncomputable section
namespace ActualMeasuredForestLeaf432
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01

theorem actualHaarRightMap (g : SU2) :
    Measure.map (fun v : SU2 => v*g) gaugeHaar = gaugeHaar := by
  letI : IsProbabilityMeasure (Measure.map (fun v : SU2 => v*g) gaugeHaar) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  exact XuGap.ActualSU2HaarU01.haar_unique _

local instance actualHaarRight : Measure.IsMulRightInvariant gaugeHaar :=
  ⟨actualHaarRightMap⟩

theorem actualHaarInverse : gaugeHaar.inv = gaugeHaar := by
  letI : IsProbabilityMeasure gaugeHaar.inv := by
    change IsProbabilityMeasure (Measure.map Inv.inv gaugeHaar)
    exact Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact XuGap.ActualSU2HaarU01.haar_unique _

local instance actualHaarInv : Measure.IsInvInvariant gaugeHaar :=
  ⟨actualHaarInverse⟩

/-- Actual transformed path holonomy under its child site rotation, with
    every physical original link and parent rotation held. -/
def leafHolonomy (g u child : SU2) : SU2 := g*u*child⁻¹

theorem actualLeafMap (g u : SU2) :
    Measure.map (leafHolonomy g u) gaugeHaar = gaugeHaar := by
  change Measure.map (fun child : SU2 => g*u*child⁻¹) gaugeHaar = gaugeHaar
  simpa [div_eq_mul_inv] using
    (Measure.map_div_left_eq_self gaugeHaar (g*u))

theorem actualLeafIntegral (g u : SU2) (F : SU2 → ℂ) :
    (∫ child : SU2, F (leafHolonomy g u child) ∂gaugeHaar) =
    ∫ v : SU2, F v ∂gaugeHaar := by
  simpa [leafHolonomy,div_eq_mul_inv] using
    (integral_div_left_eq_self F gaugeHaar (g*u))

#print axioms actualHaarRightMap
#print axioms actualHaarInverse
#print axioms actualLeafMap
#print axioms actualLeafIntegral
end ActualMeasuredForestLeaf432
