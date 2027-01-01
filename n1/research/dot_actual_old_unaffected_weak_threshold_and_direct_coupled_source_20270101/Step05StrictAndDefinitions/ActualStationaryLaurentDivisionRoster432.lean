import ActualStationaryLaurentMonomialDivision432
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Function.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Actual relative exponent bank for the original n=3 or n=4
stationary coefficient (k=n−1 independent momentum groups,
four physical axes per group). -/
abbrev ActualStationaryLaurentExponent432 (k:ℕ) := Fin k×Fin 4→ℤ

/-- Division keeps every signed partial coordinate occurrence,
before any equal-output exponent grouping. -/
abbrev ActualStationaryLaurentDivisionKey432
    (k:ℕ)(q:Fin k×Fin 4):=
  Σ n:ActualStationaryLaurentExponent432 k, Fin ((n q).natAbs)

def actualStationaryLaurentPartialExp432
    (a:ℤ)(j:Fin a.natAbs):ℤ:=
  if a<0 then a+(j.val:ℤ) else (j.val:ℤ)

def actualStationaryLaurentDivisionSign432 (a:ℤ):ℝ:=
  if a<0 then -1 else 1

def actualStationaryLaurentDivExponent432
    {k:ℕ}(q:Fin k×Fin 4)(p:ActualStationaryLaurentDivisionKey432 k q):
    ActualStationaryLaurentExponent432 k:=
  Function.update p.1 q (actualStationaryLaurentPartialExp432 (p.1 q) p.2)

def actualStationaryLaurentDivValue432
    {k:ℕ}(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)
    (p:ActualStationaryLaurentDivisionKey432 k q):ℝ:=
  actualStationaryLaurentDivisionSign432 (p.1 q)*C p.1

/-- One true partial coordinate changes; all other actual
numbered relative displacement coordinates survive exactly. -/
theorem actualStationaryLaurentDivOther432
    {k:ℕ}(q r:Fin k×Fin 4)(h:r≠q)
    (p:ActualStationaryLaurentDivisionKey432 k q):
    actualStationaryLaurentDivExponent432 q p r=p.1 r:=by
  simp [actualStationaryLaurentDivExponent432,h,Ne.symm h]

theorem actualStationaryLaurentDivRead432
    {k:ℕ}(q:Fin k×Fin 4)(p:ActualStationaryLaurentDivisionKey432 k q):
    actualStationaryLaurentDivExponent432 q p q=
      actualStationaryLaurentPartialExp432 (p.1 q) p.2:=by
  simp [actualStationaryLaurentDivExponent432]

/-- Each source coefficient is charged once for every true
partial coordinate occurrence; repeated output exponents are
not dropped. This is the pre-sum price before Fourier grouping. -/
theorem actualStationaryLaurentDivOnePrice432
    {k:ℕ}(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)
    (n:ActualStationaryLaurentExponent432 k):
    (∑ j:Fin ((n q).natAbs),|actualStationaryLaurentDivValue432 q C ⟨n,j⟩|)=
      ((n q).natAbs:ℝ)*|C n|:=by
  have hsign:|actualStationaryLaurentDivisionSign432 (n q)|=1:=by
    unfold actualStationaryLaurentDivisionSign432
    split <;> norm_num
  simp [actualStationaryLaurentDivValue432,abs_mul,hsign,nsmul_eq_mul]

/-- Literal signed grouped coefficient after actual path/absolute
summability is supplied. This constructor alone does not certify
summability, analytic width, or exterior lift exactness. -/
def actualStationaryLaurentDivCoeff432
    {k:ℕ}(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)
    (m:ActualStationaryLaurentExponent432 k):ℝ:=
  ∑' p:ActualStationaryLaurentDivisionKey432 k q,
    if actualStationaryLaurentDivExponent432 q p=m then
      actualStationaryLaurentDivValue432 q C p else 0

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryLaurentDivOther432
#print axioms Step17Source.Occupied.Marked.actualStationaryLaurentDivRead432
#print axioms Step17Source.Occupied.Marked.actualStationaryLaurentDivOnePrice432
