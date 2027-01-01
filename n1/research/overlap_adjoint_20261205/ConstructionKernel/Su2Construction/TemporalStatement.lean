import Su2Construction.TestStatement
import Su2Construction.TimeStatement
import Su2Construction.ChartStatement
import Su2Construction.SmearStatement

/-! The same unnormalized source coefficients, the same gauge integral,
and the same residual mass. No positivity of the reflected form is assumed. -/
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

def TemporalConstruction : Prop :=
  AxialConstruction ∧
  (∀ r, TestLaw r ∧ TimeLaw r ∧ ChartLaw r ∧ SmearLaw r) ∧
  (∀ s : ActualU1ResidualStage,
    FiniteStage s.reference s.mass ∧ HaarLaw s.reference s.mass ∧
    LocalityLaw s.reference s.mass ∧ PhysicalAxialLaw s.reference ∧
    TestLaw s.reference ∧ TimeLaw s.reference ∧ ChartLaw s.reference ∧ SmearLaw s.reference ∧
    (∀ q : ActualU1FiniteSourceRequest s.reference,
      testIntegral s.reference s.mass
        (chart s.reference 1 (chart s.reference (-1) (insertion s.reference (fun _ => 1) q.rows)))
        Set.univ = s.read q.degree q.rows) ∧
    (0 < s.mass → ∀ P Q : SourcePolynomial s.reference,
      finiteTest s.reference s.mass P → finiteTest s.reference s.mass Q →
      ‖timePair s.reference s.mass P Q‖ ≤
        testNorm s.reference s.mass P * testNorm s.reference s.mass Q))

end XuGap.Su2Construction
end
