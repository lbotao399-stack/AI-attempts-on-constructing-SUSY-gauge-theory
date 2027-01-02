import Su2Construction.AntiLift
import Su2Construction.MirrorRead
import Su2Construction.MoveRow
import Su2Construction.TorusShift

/-! Time is the last coordinate. First reflect about zero, with
the antiperiodic sign of the lift to the integers, then shift by one. -/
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

def timeVector (s : ℤ) : Fin 4 → ℤ := fun d => if d = 3 then s else 0

def timeMove (s : ℤ) : Move n := translate (timeVector s)

def mirrorSlot (i : Slot n) : Slot n := (rsite 3 i.1,i.2.1.rev,i.2.2)

def mirrorSign (i : Slot n) : ℂ :=
  -rsgn 3 i.1 * (if i.2.1 = 0 ∨ i.2.1 = 3 then -1 else 1)

def mirrorRow (n : ℕ) [NeZero n] : Test (Slot n) →ₛₗ[starRingEnd ℂ] Test (Slot n) :=
  conjugateRow (-mirT 3)

def timeRow (s : ℤ) : Test (Slot n) →ₗ[ℂ] Test (Slot n) := (timeMove s).row

def reflectedLinks (U : Config n) : Config n := rcfg 3 ((timeMove 1).cfg U)

def reflectedRow (n : ℕ) [NeZero n] : Test (Slot n) →ₛₗ[starRingEnd ℂ] Test (Slot n) :=
  (timeRow 1).comp (mirrorRow n)

def moveSource (r : FixedRegulator) (τ : Move r.geometry.n) (P : SourcePolynomial r) :
    SourcePolynomial r := fun U => ExteriorAlgebra.map τ.row (P (τ.cfg U))

def mirrorSource (r : FixedRegulator) (P : SourcePolynomial r) : SourcePolynomial r :=
  fun U => (liftReverse (mirrorRow r.geometry.n)).action (P (rcfg 3 U))

def timeShift (r : FixedRegulator) (s : ℤ) := moveSource r (timeMove s)

def reflected (r : FixedRegulator) (P : SourcePolynomial r) :=
  timeShift r 1 (mirrorSource r P)

def timePair (r : FixedRegulator) (m : ℝ) (P Q : SourcePolynomial r) :=
  testIntegral r m (reflected r P * Q) Set.univ

end XuGap.Su2Construction
end
