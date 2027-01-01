import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-! Literal original actualRotationCharge and actualRotationProjectedWord
from ActualOccupiedComparisonGeneratorCore432, with SignedSlot F
definitionally Sum F F. Extract unchanged into isolated arithmetic core.
Do not duplicate original declarations in full source integration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
variable {F:Type*}

def actualRotationCharge:Sum F F→ℤ
  | .inl _=>1
  | .inr _=>-1

def actualRotationProjectedWord (w:List (Sum F F)):Prop:=
  (4:ℤ) ∣ (w.map actualRotationCharge).sum

def actualRotationRemover432:Sum F F→Bool
  | .inl _=>false
  | .inr _=>true

theorem actualRotationLengthCharge432 (w:List (Sum F F)):
    (w.length:ℤ)=(w.map actualRotationCharge).sum+
      2*(w.countP actualRotationRemover432:ℤ):=by
  induction w with
  | nil=>rfl
  | cons a l ih=>
    cases a <;> simp [actualRotationCharge,actualRotationRemover432,List.countP_cons] <;> omega

theorem actualRotationProjectedWordEven432 (w:List (Sum F F))
    (h:actualRotationProjectedWord w):w.length%2=0:=by
  obtain ⟨q,hq⟩:=h
  have he:=actualRotationLengthCharge432 w
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRotationProjectedWordEven432

