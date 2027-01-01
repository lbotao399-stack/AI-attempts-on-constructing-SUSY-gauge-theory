import Su2Construction.TimeData

/-! Smearing on all integer tuples. A doubled period keeps both
parities, so the finite sum of fibre totals still belongs to the same
polynomial algebra. -/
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

open Torus
variable {n k : ℕ} [NeZero n]

def timeWord (r : FixedRegulator) (P : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
    SourcePolynomial r := (List.ofFn (fun j => timeShift r (t j) (P j))).prod

def windClass (n : ℕ) [NeZero n] (t : Fin k → ℤ) : Fin k → Fin (2*n) :=
  fun i => cls (2*n) (t i)

def windWeight {J I : Type} [DecidableEq I] (f : J → I) (h : J → ℂ) (i : I) : ℂ :=
  ∑' t, if f t = i then h t else 0

def smearTime (r : FixedRegulator) (P : Fin k → SourcePolynomial r) (h : (Fin k → ℤ) → ℂ) :
    SourcePolynomial r :=
  ∑ i : Fin k → Fin (2*r.geometry.n), windWeight (windClass r.geometry.n) h i •
    timeWord r P (fun j => (i j).val)

end XuGap.Su2Construction
end
