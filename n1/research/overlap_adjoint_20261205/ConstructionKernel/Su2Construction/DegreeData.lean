import Su2Construction.WickData

/-! Truncation of a polynomial commutes with equality on the actual
gauge domain. It does not impose any restriction on its presentations. -/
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

def degreeCut (I : Type) (d : ℕ) : Bra I →ₗ[ℂ] Bra I :=
  ExteriorAlgebra.liftAlternating (fun k =>
    if k ≤ d then ExteriorAlgebra.ιMulti ℂ k else 0)

def cutSource (r : FixedRegulator) (d : ℕ) (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => degreeCut r.slots d (P U)

def degreeAtMost (r : FixedRegulator) (d : ℕ) (P : SourcePolynomial r) :=
  sameSource r (cutSource r d P) P

def contactCost (μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => contactCost μ (k+1) + (k+1 : ℕ) * μ * contactCost μ k

end XuGap.Su2Construction
end
