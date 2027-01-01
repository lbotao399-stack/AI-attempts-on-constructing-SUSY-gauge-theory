import Su2Construction.TestData
import Su2Construction.Range

/-! Local coefficient bounds are stated before inserting a matrix.
All rows retain their actual spin, color, and site slots. -/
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

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}


variable {k : ℕ}

structure WordBounds (r : FixedRegulator) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (C : ℝ) (L : Fin k → ℝ) : Prop where
  coeff : Measurable c
  rows : Measurable f
  scalar : 0 ≤ C
  lengths : ∀ i, 0 ≤ L i
  bounded : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C
  sized : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i

def dressed (r : FixedRegulator) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) (A : r.gaugeConfig → Op r.geometry.n) :
    SourcePolynomial r := insertion r c (fun U j => f U j ᵥ* A U)

end XuGap.Su2Construction
end
