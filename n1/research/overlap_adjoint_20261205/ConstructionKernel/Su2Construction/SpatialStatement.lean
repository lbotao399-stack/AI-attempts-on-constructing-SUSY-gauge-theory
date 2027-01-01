import Su2Construction.BoxStatement
import Su2Construction.DressStatement
import Su2Construction.RadiusStatement

/-! Exact comparison between boxes and quantitative estimates in the
original normalized forms are distinct conclusions on the same data. -/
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

def SpatialConstruction : Prop :=
  TemporalConstruction ∧ BoxLaw ∧ RadiusLaw ∧ (∀ r, DressLaw r) ∧
  (∀ s : ActualU1ResidualStage, FiniteStage s.reference s.mass ∧
    LocalityLaw s.reference s.mass ∧ TestLaw s.reference ∧ TimeLaw s.reference ∧
    ChartLaw s.reference ∧ SmearLaw s.reference ∧ DressLaw s.reference ∧
    (∀ q : ActualU1FiniteSourceRequest s.reference,
      testIntegral s.reference s.mass (insertion s.reference (fun _ => 1) q.rows) Set.univ =
        s.read q.degree q.rows) ∧
    (0 < s.mass → ∀ (d p : ℕ) (P : SourcePolynomial s.reference),
      finiteTest s.reference s.mass P → degreeAtMost s.reference d P →
      ∀ S, ‖testIntegral s.reference s.mass (dressSource s.reference overlap P) S -
        testIntegral s.reference s.mass (dressSource s.reference (partialOverlap p) P) S‖ ≤
        ((1+256*(1023/1024:ℝ)^p)^d-1) * testNorm s.reference s.mass P))

end XuGap.Su2Construction
end
