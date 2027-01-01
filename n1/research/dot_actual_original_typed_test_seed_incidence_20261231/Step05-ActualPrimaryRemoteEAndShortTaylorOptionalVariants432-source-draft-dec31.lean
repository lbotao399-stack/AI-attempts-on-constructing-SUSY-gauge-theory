import ActualFirstOptionalVariantRootSelection432
import Mathlib.Tactic

/-! Original primary §11.1 (11.6), not occupied numbered linear E
occurrence. Raw E Mayer and exclusive remote principal/companion
are same actual physical E key, complete hard/int input lists.
Short Taylor grades stay INSIDE one Mayer exponent. Physical
grouped E callback and actual selector/analytic receipts separate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {Z I:Type}[DecidableEq I]

def actualPrimaryEHardProduct432 (R:Finset I)(χ:I→Z→ℝ)(z:Z):ℝ:=
  ∏i∈R,χ i z

def actualPrimaryERaw432 (R:Finset I)(hard:I→Z→ℝ)
    (E:Z→ℂ)(good:Z→Bool)(z:Z):ℂ:=
  if good z then actualFirstOptionalExponentMayer432
    (E z*(actualPrimaryEHardProduct432 R hard z:ℂ)) else 0

/-- Principal germ is evaluated only when the COMPLETE χint
product is nonzero. It is the same E on its actual smooth good
domain, not an independently fitted primitive. -/
def actualPrimaryEPrincipal432 (R:Finset I)(hard intr:I→Z→ℝ)
    (smoothE:Z→ℂ)(z:Z):ℂ:=by
  classical
  let w:=actualPrimaryEHardProduct432 R intr z
  exact if w=0 then 0 else actualFirstOptionalExponentMayer432
    ((w:ℂ)*smoothE z*(actualPrimaryEHardProduct432 R hard z:ℂ))

def actualPrimaryECompanion432 (R:Finset I)(hard intr:I→Z→ℝ)
    (E smoothE:Z→ℂ)(good:Z→Bool)(z:Z):ℂ:=
  actualPrimaryERaw432 R hard E good z-
    actualPrimaryEPrincipal432 R hard intr smoothE z

theorem actualPrimaryEExclusive432 (R:Finset I)(hard intr:I→Z→ℝ)
    (E smoothE:Z→ℂ)(good:Z→Bool)(z:Z):
    1+actualPrimaryEPrincipal432 R hard intr smoothE z+
      actualPrimaryECompanion432 R hard intr E smoothE good z=
    1+actualPrimaryERaw432 R hard E good z:=by
  unfold actualPrimaryECompanion432
  ring

theorem actualPrimaryECompanion_zero_plateau432
    (R:Finset I)(hard intr:I→Z→ℝ)
    (E smoothE:Z→ℂ)(good:Z→Bool)(z:Z)
    (hgood:good z=true)(hE:E z=smoothE z)
    (hint:∀i∈R,intr i z=1):
    actualPrimaryECompanion432 R hard intr E smoothE good z=0:=by
  classical
  have hw:actualPrimaryEHardProduct432 R intr z=1:=by
    unfold actualPrimaryEHardProduct432
    rw [Finset.prod_congr rfl hint]
    simp
  simp [actualPrimaryECompanion432,actualPrimaryERaw432,
    actualPrimaryEPrincipal432,hgood,hE,hw]

inductive ActualPrimaryEVariant432
  | raw | principal | companion
  deriving DecidableEq, Fintype

/-- True original remoteness test selects either sole raw or two
exclusive alternatives. Ineligible chosen branch is zero, not an
additional absent branch. Structural test/read retention separate. -/
def actualPrimaryEVariantValue432
    (remote:Bool)(R:Finset I)(hard intr:I→Z→ℝ)
    (E smoothE:Z→ℂ)(good:Z→Bool)(z:Z):
    ActualPrimaryEVariant432→ℂ
  | .raw=>if remote then 0 else actualPrimaryERaw432 R hard E good z
  | .principal=>if remote then actualPrimaryEPrincipal432 R hard intr smoothE z else 0
  | .companion=>if remote then actualPrimaryECompanion432 R hard intr E smoothE good z else 0

theorem actualPrimaryEVariantSum432
    (remote:Bool)(R:Finset I)(hard intr:I→Z→ℝ)
    (E smoothE:Z→ℂ)(good:Z→Bool)(z:Z):
    actualPrimaryEVariantValue432 remote R hard intr E smoothE good z .raw+
    actualPrimaryEVariantValue432 remote R hard intr E smoothE good z .principal+
    actualPrimaryEVariantValue432 remote R hard intr E smoothE good z .companion=
    actualPrimaryERaw432 R hard E good z:=by
  cases remote <;> simp [actualPrimaryEVariantValue432,actualPrimaryECompanion432] <;> ring

/-- Original §14 coupling deficit, for POSITIVE field degree
short terms carrying an integer inverse-coupling power β^r.
Zero/nonpositive deficits require their separate stationary/constant
registration. Exponentially small quadratic mismatch is explicitly
grade 3, not inferred from this generic arithmetic. -/
def actualPrimaryPositiveDeficitGrade432 (n r:ℕ):Option ℕ:=
  if 2*r<n then some (min 3 (n-2*r)) else none

/-- Exceptional component gets one WHOLE grade-three multiplier.
Internal exceptional exponentials remain unscaled; any genuine
short components keep their own original internal grades. -/
def actualPrimaryExceptionalComponentGrade432 (exceptional:Bool)
    (gradeParam value:ℂ):ℂ:=
  if exceptional then gradeParam^3*value else value

theorem actualPrimaryExceptionalComponentGrade_one432
    (exceptional:Bool)(value:ℂ):
    actualPrimaryExceptionalComponentGrade432 exceptional 1 value=value:=by
  cases exceptional <;> simp [actualPrimaryExceptionalComponentGrade432]

/-- Original short analytic protected Taylor pieces at one physical
S label. Every Taylor piece and exact remainder uses SAME outer
profile; a grade parameter lives inside one Mayer exponent. -/
def actualPrimaryShortTaylorExponent432 {J:Type}[Fintype J]
    (grade:J→ℕ)(pieces:J→Z→ℂ)(outer:Z→ℝ)(z:Z)(gradeParam:ℂ):ℂ:=
  ∑j,gradeParam^(grade j)*(outer z:ℂ)*pieces j z

def actualPrimaryShortTaylorMayer432 {J:Type}[Fintype J]
    (grade:J→ℕ)(pieces:J→Z→ℂ)(outer:Z→ℝ)(z:Z)(gradeParam:ℂ):ℂ:=
  actualFirstOptionalExponentMayer432
    (actualPrimaryShortTaylorExponent432 grade pieces outer z gradeParam)

theorem actualPrimaryShortTaylorMayer_one432 {J:Type}[Fintype J]
    (grade:J→ℕ)(pieces:J→Z→ℂ)(outer:Z→ℝ)(z:Z)(F:Z→ℂ)
    (hExact:(∑j,pieces j z)=F z):
    actualPrimaryShortTaylorMayer432 grade pieces outer z 1=
      actualFirstOptionalExponentMayer432 ((outer z:ℂ)*F z):=by
  unfold actualPrimaryShortTaylorMayer432 actualPrimaryShortTaylorExponent432
  simp only [one_pow,one_mul,←Finset.mul_sum,hExact]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPrimaryEVariantSum432
#print axioms Step17Source.Occupied.HardTwo.actualPrimaryShortTaylorMayer_one432
