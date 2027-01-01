import Su2Construction.TimeData
import Su2Construction.DressData

/-! One set of signed integer labels, used at every equal-sided regulator.
A cylinder coefficient agrees across any two sufficiently large boxes
whenever their actual stored links agree on the specified cube. The
families below are algebraic. Measurability and size are separate. -/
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


abbrev CoverSite := Fin 4 → ℤ
abbrev CoverSlot := CoverSite × Fin 4 × Fin 3

def inCube (d : ℕ) (x : CoverSite) := ∀ j, |x j| ≤ (d:ℤ)

def projectSite (n : ℕ) [NeZero n] (x : CoverSite) : Site n :=
  (cls n (x 0),cls n (x 1),cls n (x 2),cls n (x 3))

def projectSlot (n : ℕ) [NeZero n] (i : CoverSlot) : Slot n :=
  (projectSite n i.1,i.2)

def liftSign (n : ℕ) [NeZero n] (x : CoverSite) : ℂ :=
  ∏ j, turnSign n (x j) 0

def boxRow (n : ℕ) [NeZero n] (i : CoverSlot) : Test (Slot n) :=
  Pi.single (projectSlot n i) (liftSign n i.1)

def agreesIn (d : ℕ) {n l : ℕ} [NeZero n] [NeZero l] (U : Config n) (V : Config l) :=
  ∀ x, inCube d x → ∀ j, U (projectSite n x,j) = V (projectSite l x,j)

abbrev BoxScalar := ∀ r : FixedRegulator, r.gaugeConfig → ℂ
abbrev BoxVector := ∀ r : FixedRegulator, SourceRow r
abbrev BoxTest := ∀ r : FixedRegulator, SourcePolynomial r

def cylinder (d : ℕ) (c : BoxScalar) : Prop :=
  ∀ (r s : FixedRegulator), 2*d < r.geometry.n → 2*d < s.geometry.n →
    ∀ (U : r.gaugeConfig) (V : s.gaugeConfig), agreesIn d U V → c r U = c s V

inductive boxVector (d : ℕ) : BoxVector → Prop where
  | basis (i : CoverSlot) (hi : inCube d i.1) :
    boxVector d (fun r _ => boxRow r.geometry.n i)
  | zero : boxVector d 0
  | add {v w} : boxVector d v → boxVector d w → boxVector d (v+w)
  | smul {c : BoxScalar} {v} : cylinder d c → boxVector d v →
    boxVector d (fun r U => c r U • v r U)

inductive boxTest (d : ℕ) : BoxTest → Prop where
  | word {k : ℕ} (c : BoxScalar) (v : Fin k → BoxVector) (hc : cylinder d c)
      (hv : ∀ j, boxVector d (v j)) :
    boxTest d (fun r => insertion r (c r) (fun U j => v j r U))
  | zero : boxTest d 0
  | add {X Y} : boxTest d X → boxTest d Y → boxTest d (X+Y)

open Classical in
def bridgeEntry (d n l : ℕ) [NeZero n] [NeZero l] (j : Slot n) : Test (Slot l) :=
  if h : ∃ i : CoverSlot, inCube d i.1 ∧ projectSlot n i = j then
    liftSign n h.choose.1 • boxRow l h.choose else 0

def bridgeRow (d n l : ℕ) [NeZero n] [NeZero l] :
    Test (Slot n) →ₗ[ℂ] Test (Slot l) :=
  Matrix.vecMulLinear (Matrix.of (bridgeEntry d n l))

abbrev BoxMatrix := ∀ r : FixedRegulator, r.gaugeConfig → Op r.geometry.n

def boxRange (b : ℕ) (A : BoxMatrix) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃u : BoxVector⦄, boxVector d u →
    boxVector (d+b) (fun r U => u r U ᵥ* A r U)

end XuGap.Su2Construction
end
