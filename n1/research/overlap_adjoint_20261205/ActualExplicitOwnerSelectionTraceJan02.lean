import ActualExplicitLocalMasterProjectionJan02
import ActualExplicitRareRoleVariantsJan02
import ActualOldOccupiedInheritedGuardedPrior432

/-! Literal local numeric source identity: original independent
per-key physical source choice, old numbered role first bases and
marks, regional ordinal, absolute physical O/C path labels, exact
rare variants. No outside completion ordinal. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section

/-- Numerical guard identities are NOT determined by a union of
reads: different active hard/int sets or ordered rare arguments
can have exactly the same raw/Z support. Store the literal
original per-role numerical data as part of the local label.
The orbit fields are structural inputs for its later exact
common-profile correction, not a changed guard. -/
inductive ActualExplicitLocalGuardTraceJan02 (Site Link:Type) where
  | none
  | E (support:Finset Site) (hard int:Finset Link)
      (remote:Bool) (variant:ActualOldOccupiedEVariant432)
      (raw orbitRaw orbitInt:Finset Link)
      (rareArgs:List Link)
  | K (support flags:Finset Site) (hard:Finset Link)

structure ActualExplicitOwnerSelectionTraceJan02
    (Key Basis Mark K0 Out Guard:Type)(OP:PathMatrix K0 Out)(CP:PathMatrix K0 K0)
    (Independent:Key→Type)(MaskQuery:Type) where
  independent:Σk:Key,Independent k
  prior:List (ℕ×Basis×Finset Mark)
  regions:List (ℕ×ℕ)
  assignment:List (ActualExplicitAbsoluteSlotLabelJan02 OP CP)
  Evariant:Option (Bool×Option ℕ)
  defaultRepresentative:Option ℕ
  guard:Guard
  maskQuery:MaskQuery

/-- Decode the exact original list-product index, first
(regional reversed) row is outermost as in original flatMap.
There is no admissible j when any row has length zero. -/
def actualExplicitRegionalOrdinalDecodeJan02 : List ℕ→ℕ→List ℕ
  | [],_=>[]
  | n::ns,j=>(j/ns.prod)::actualExplicitRegionalOrdinalDecodeJan02 ns (j%ns.prod)

end
end Step17Source.Occupied.Marked
