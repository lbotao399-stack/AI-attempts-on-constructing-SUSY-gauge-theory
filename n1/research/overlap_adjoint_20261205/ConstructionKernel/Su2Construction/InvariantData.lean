import Su2Construction.TestData
import SeaRoots.Law

/-! Gauge invariance is tested after summing and multiplying the
physical rows, as equality of polynomials on the active domain. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

open SeaRoots
def gaugeRow {n : ℕ} (g : Frames n) : Test (Slot n) →ₗ[ℂ] Test (Slot n) :=
  Matrix.vecMulLinear (star (frame g))

def invariantSource (r : FixedRegulator) (P : SourcePolynomial r) :=
  ∀ (g : Frames r.geometry.n) (U : r.gaugeConfig), gaugeDensity r.beta U ≠ 0 →
    P (SeaRoots.gauge g U) = ExteriorAlgebra.map (gaugeRow g) (P U)

end XuGap.Su2Construction
end
