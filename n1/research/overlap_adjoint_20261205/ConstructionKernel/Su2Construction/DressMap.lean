import Su2Construction.DressData

/-! The entire polynomial is dressed by the exterior-algebra functor.
It is unnecessary to factor a gauge singlet into gauge singlets. -/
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


def dressSource (r : FixedRegulator) (A : r.gaugeConfig → Op r.geometry.n)
    (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => ExteriorAlgebra.map (Matrix.vecMulLinear (A U)) (P U)

end XuGap.Su2Construction
end
