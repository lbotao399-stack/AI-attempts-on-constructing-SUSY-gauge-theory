import ActualLemma11OptionalVariantExpansion432
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! Reconstruct missing actual first root selection: one selected
physical key with its actual dependent variant. Absent factor
equals 1 without reading any variant; original default protector
outside delta, original energy Mayer exp(-A)-1. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {Key:Type*}[Fintype Key][DecidableEq Key]
variable {Variant:Key→Type*}[∀k,Fintype (Variant k)]

abbrev ActualFirstSelectedOptionalKey432 (choice:∀k,Option(Variant k)):=
  {k:Key // k∈actualOptionalSelectedKeys choice}

def actualFirstSelectedVariant432 (choice:∀k,Option(Variant k))
    (k:ActualFirstSelectedOptionalKey432 choice):Variant k.1:=
  (choice k.1).get (by
    simpa [actualOptionalSelectedKeys] using k.2)

def actualFirstSelectedVariantLabel432 (choice:∀k,Option(Variant k)):
    ActualFirstSelectedOptionalKey432 choice ↪ (Σk:Key,Variant k) where
  toFun k:=⟨k.1,actualFirstSelectedVariant432 choice k⟩
  inj' := by
    intro a b h
    exact Subtype.ext (congrArg Sigma.fst h)

/-- Literal original optional default value-minus-one with
protector OUTSIDE the difference (not exponentiated). -/
def actualFirstOptionalDefault432 (A protector:ℂ):ℂ:=
  (A-1)*protector

/-- Literal negative energy exponent, not sign-reversed Mayer. -/
def actualFirstOptionalExponentMayer432 (A:ℂ):ℂ:=
  Complex.exp (-A)-1

theorem actualFirstOptionalExponentMayer_bound432 (A:ℂ):
    ‖actualFirstOptionalExponentMayer432 A‖≤‖A‖*Real.exp ‖A‖:=by
  simpa [actualFirstOptionalExponentMayer432] using
    Complex.norm_exp_sub_sum_le_norm_mul_exp (-A) 1

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstOptionalExponentMayer_bound432
