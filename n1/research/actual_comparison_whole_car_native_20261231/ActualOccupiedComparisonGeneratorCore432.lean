import ActualComparisonCanonicalCARCore432
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Original Rotation(1)--(3): literal centered paired Bogoliubov
generator D(P), not a difference of Pfaffian denominators or
independent Wick expectations. Its commutator on a single signed
letter is the exact CAR linear action. First bare rotation has
no stationary graph/scalar dressing. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
open CliffordAlgebra Matrix
open scoped Matrix BigOperators
variable {F:Type*}[Fintype F][DecidableEq F]

abbrev ActualQuadraticWord (F:Type*) := ℂ×SignedSlot F×SignedSlot F

def actualRotationQuadraticMatrix (P J:Matrix F F ℂ):Matrix F F ℂ:=
  (P-(1/2:ℂ) • 1)*J

/-- Ordered summation i,j (both orders) and explicit π/4.
Removal words reverse the two creation indices under adjoint.
Not the physical Majorana C in place of J_spin. -/
def actualRotationQuadraticTerm (P J:Matrix F F ℂ)
    (p:Bool×F×F):ActualQuadraticWord F:=
  let a:=actualRotationQuadraticMatrix P J p.2.1 p.2.2
  if p.1 then (-((Real.pi:ℂ)/4)*star a,.inr p.2.2,.inr p.2.1)
  else (((Real.pi:ℂ)/4)*a,.inl p.2.1,.inl p.2.2)

def actualQuadraticCARWord (q:ActualQuadraticWord F):ActualComparisonClifford F:=
  q.1 • actualComparisonCARWord [q.2.1,q.2.2]

def actualRotationD (P J:Matrix F F ℂ):ActualComparisonClifford F:=
  ∑p:Bool×F×F,actualQuadraticCARWord (actualRotationQuadraticTerm P J p)

def actualCARPairing (x y:SignedSlot F):ℂ:=
  actualComparisonHalfCAR x y+actualComparisonHalfCAR y x

/-- [xy,z]=x{y,z}−{x,z}y. This is why the conjugation series acts on
individual letters with one finite matrix, even if the original
word degree grows. No trace or cyclic argument. -/
def actualQuadraticAdEntry (q:ActualQuadraticWord F)(out inSlot:SignedSlot F):ℂ:=
  q.1*(actualCARPairing q.2.2 inSlot*(if out=q.2.1 then 1 else 0)-
     actualCARPairing q.2.1 inSlot*(if out=q.2.2 then 1 else 0))

def actualRotationAdMatrix (P J:Matrix F F ℂ):Matrix (SignedSlot F) (SignedSlot F) ℂ:=
  fun i j=>∑p:Bool×F×F,actualQuadraticAdEntry (actualRotationQuadraticTerm P J p) i j

theorem actualQuadraticCARcomm (x y z:SignedSlot F):
    let X:=ι actualComparisonQuadratic (signedBasis _ x)
    let Y:=ι actualComparisonQuadratic (signedBasis _ y)
    let Z:=ι actualComparisonQuadratic (signedBasis _ z)
    X*Y*Z-Z*X*Y=actualCARPairing y z • X-actualCARPairing x z • Y:=by
  intro X Y Z
  have hyz:Y*Z+Z*Y=algebraMap ℂ (ActualComparisonClifford F) (actualCARPairing y z):=
    actualComparisonCAR_pair y z
  have hxz:X*Z+Z*X=algebraMap ℂ (ActualComparisonClifford F) (actualCARPairing x z):=
    actualComparisonCAR_pair x z
  calc
    X*Y*Z-Z*X*Y=X*(Y*Z+Z*Y)-(X*Z+Z*X)*Y:=by noncomm_ring
    _=_:=by
      rw [hyz,hxz]
      rw [← (Algebra.commutes (R:=ℂ) (A:=ActualComparisonClifford F) (actualCARPairing y z) X)]
      simp only [Algebra.smul_def]

def actualRotationAdExp (P J:Matrix F F ℂ)(t:ℝ):
    Matrix (SignedSlot F) (SignedSlot F) ℂ:=
  ∑'k:ℕ,((t:ℂ)^k/(k.factorial:ℂ)) • (actualRotationAdMatrix P J)^k

/-- One Duhamel quadratic term before ordered simplex integration.
A literal occurrence of ΔD (P1−P0) is conjugated on its two
separate signed slots by the same true D(P1) linear ad. The
original pathwise ΔD must be grouped by shared physical reads
before its absolute price. -/
def actualRotationDuhamelCoeff (P1 P0 J:Matrix F F ℂ)
    (p:Bool×F×F)(x y:SignedSlot F)(t:ℝ):ℂ:=
  let q1:=actualRotationQuadraticTerm P1 J p
  let q0:=actualRotationQuadraticTerm P0 J p
  (q1.1-q0.1)*actualRotationAdExp P1 J t x q1.2.1*
    actualRotationAdExp P1 J t y q1.2.2

/-- Ordered simplex for an actual finite list of coefficient functions,
first in the list acts at latest time. In the constant case the
literal factorial appears; no independent times per comparison
kernel. -/
def actualRotationSimplex :List (ℝ→ℂ)→ℝ→ℂ
  | [],_=>1
  | f::rest,T=>∫t in (0:ℝ)..T,f t*actualRotationSimplex rest t

def actualRotationCharge :SignedSlot F→ℤ
  | .inl _=>1
  | .inr _=>-1

def actualRotationProjectedWord (w:List (SignedSlot F)):Prop:=
  (4:ℤ) ∣ (w.map actualRotationCharge).sum

/-- Original P4 applied to the whole region comparison term, no
fictitious termwise rank restriction on individual generator. -/
def actualRotationDuhamelWord (P1 P0 J:Matrix F F ℂ)
    (terms:List ((Bool×F×F)×SignedSlot F×SignedSlot F)):
    PhysicalComparisonTerm F:=by
  classical
  let w:=terms.flatMap fun p=>[p.2.1,p.2.2]
  exact (if actualRotationProjectedWord w then
    actualRotationSimplex (terms.map fun p=>actualRotationDuhamelCoeff P1 P0 J p.1 p.2.1 p.2.2) 1
    else 0,w)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualQuadraticCARcomm
