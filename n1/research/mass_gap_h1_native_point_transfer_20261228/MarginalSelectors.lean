import D4Bridge.MarginalMass

/-! The threshold is tested against the full marked configuration. The selector need not come from a coarse coordinate. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {b : Micro S}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {f g : MagCoord → ℝ}

def selectorBounds (b : Micro S) (f g : MagCoord → ℝ) (r : ℝ) :=
  ∀ A : Set (Config b.side), MeasurableSet A →
    r ≤ ∫ U, A.piecewise (normalizedEndpoint b f (f+g))
      (normalizedEndpoint b g (f+g)) U ∂linkMeasure b.side

theorem selectors_iff (b : Micro S) (f g : MagCoord → ℝ) (r : ℝ) :
    selectorBounds b f g r ↔ r ≤ commonWeight b f g :=
  (shared_test_iff (normalized_endpoint_integrable b f (f+g))
    (normalized_endpoint_integrable b g (f+g)) r).symm

theorem common_variation (b : Micro S) (f g : MagCoord → ℝ) :
    let L := normalizedEndpoint b f (f+g)
    let R := normalizedEndpoint b g (f+g)
    2 * commonWeight b f g =
      (∫ U, L U ∂linkMeasure b.side) + (∫ U, R U ∂linkMeasure b.side) -
      ∫ U, |L U - R U| ∂linkMeasure b.side :=
  shared_variation (normalized_endpoint_integrable b f (f+g))
    (normalized_endpoint_integrable b g (f+g))

#print axioms XuGap.NativeSchwartz.selectorBounds
#print axioms XuGap.NativeSchwartz.selectors_iff
#print axioms XuGap.NativeSchwartz.common_variation
end XuGap.NativeSchwartz
