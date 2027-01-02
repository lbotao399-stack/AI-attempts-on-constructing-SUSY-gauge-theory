import ActualExplicitLocalMasterProjectionJan02
import ActualExplicitRareRoleVariantsJan02

/-! Literal local numeric source identity: original independent
per-key physical source choice, old numbered role first bases and
marks, regional ordinal, absolute physical O/C path labels, exact
rare variants. No outside completion ordinal. Source-only. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section

structure ActualExplicitOwnerSelectionTraceJan02
    (Key Basis Mark K0 Out:Type)(OP:PathMatrix K0 Out)(CP:PathMatrix K0 K0)
    (Independent:Key→Type) where
  independent:Σk:Key,Independent k
  prior:List (ℕ×Basis×Finset Mark)
  regions:List (ℕ×ℕ)
  assignment:List (ActualExplicitAbsoluteSlotLabelJan02 OP CP)
  Evariant:Option (Bool×Option ℕ)
  defaultRepresentative:Option ℕ

/-- Decode the exact original list-product index, first
(regional reversed) row is outermost as in original flatMap.
There is no admissible j when any row has length zero. -/
def actualExplicitRegionalOrdinalDecodeJan02 : List ℕ→ℕ→List ℕ
  | [],_=>[]
  | n::ns,j=>(j/ns.prod)::actualExplicitRegionalOrdinalDecodeJan02 ns (j%ns.prod)

end
end Step17Source.Occupied.Marked
