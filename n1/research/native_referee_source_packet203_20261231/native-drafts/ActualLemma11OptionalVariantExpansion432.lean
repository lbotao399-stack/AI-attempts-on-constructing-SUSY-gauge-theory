import ActualLemma11StableRawSeedOwner432
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Original §11.1 optional physical key and exclusive variant bank.
Each key appears once, absent means literal factor one, and selected
alternatives keep their own ordered path/chain/guard roster. Scalar
algebra in even coefficient ring BEFORE the same selected integral.
No predicate/support is introduced by the absent variant. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {Key R:Type*}[Fintype Key][DecidableEq Key][CommRing R]
variable {Variant:Key→Type*}[∀k,Fintype (Variant k)]

/-- Selected factor at an actual optional physical key; none does not
call h, including no q test. -/
def actualOptionalVariantValue (h:∀k,Variant k→R)(k:Key):Option (Variant k)→R
  | none=>1
  | some v=>h k v

/-- Original exact finite optional expansion, one physical key at most
once and at most one exclusive variant per chosen key. This uses no
Mayer/cluster factorial yet; later logarithm has a distinct ordering. -/
theorem actualOptionalExclusiveExpansion (h:∀k,Variant k→R):
    (∏k, (1+∑v,h k v))=
      ∑choice:∀k,Option (Variant k),∏k,actualOptionalVariantValue h k (choice k):=by
  classical
  rw [←Fintype.prod_sum]
  apply Finset.prod_congr rfl
  intro k _
  simp [Fintype.sum_option,actualOptionalVariantValue]

/-- Actual selected optional key set only (not all possible variants).
The physical factor's actual complete read record is evaluated on
this selected bank. -/
def actualOptionalSelectedKeys (choice:∀k,Option (Variant k)):Finset Key:=
  Finset.univ.filter (fun k=>Option.isSome (choice k))

theorem actualOptionalSelectedNone (choice:∀k,Option (Variant k))(k:Key)
    (hk:k∉actualOptionalSelectedKeys choice):choice k=none:=by
  cases he:choice k with
  | none=>rfl
  | some v=>exact False.elim (hk (by simp [actualOptionalSelectedKeys,he]))

theorem actualOptionalSelectedProduct (h:∀k,Variant k→R)
    (choice:∀k,Option (Variant k)):
    (∏k,actualOptionalVariantValue h k (choice k))=
    ∏k∈actualOptionalSelectedKeys choice,actualOptionalVariantValue h k (choice k):=by
  classical
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro k _ hk
  simp [actualOptionalVariantValue,actualOptionalSelectedNone choice k hk]

/-- Ineligible selected q/other variant is zero, never a new absent
predicate. Actual direct label enumeration may discard these zero
selected branches, holding the chosen sector and eligibility tied to
the ORIGINAL selected K list. -/
def actualGuardedOptionalVariant (eligible:∀k,Variant k→Prop)
    (h:∀k,Variant k→R)(k:Key)(v:Variant k):R:=by
  classical
  exact if eligible k v then h k v else 0

/-- Selected E primitive/companion are exclusive additive alternatives,
not two independent factors and no hpr*hcomp contribution. -/
theorem actualRemoteEExclusive (raw principal:R):
    1+principal+(raw-principal)=1+raw:=by ring

/-- Exact intact-chart protector insertion. The protector can differ
from 1 off chart because the whole original intact product then zero.
This equality says nothing about an unprotected expanded activity. -/
theorem actualIntactDefaultProtector (chart default protector:R)
    (h:chart≠0→protector=1):
    chart*(1+(default-1)*protector)=chart*default:=by
  by_cases hz:chart=0
  · simp [hz]
  · rw [h hz]
    ring

/-- Same intact chart multiplier applied once; all actual local
protected replacements agree when it is live. -/
theorem actualIntactAllProtectedDefaults (chart:R)(default protector:Key→R)
    (h:chart≠0→∀k,protector k=1):
    chart*(∏k,(1+(default k-1)*protector k))=chart*∏k,default k:=by
  by_cases hz:chart=0
  · simp [hz]
  · congr 1
    apply Finset.prod_congr rfl
    intro k _
    rw [h hz k]
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOptionalExclusiveExpansion
#print axioms Step17Source.Occupied.HardTwo.actualOptionalSelectedProduct
#print axioms Step17Source.Occupied.HardTwo.actualIntactAllProtectedDefaults
