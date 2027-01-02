import ActualExplicitIntrinsicStageRosterJan02
import ActualIntrinsicStaticRegionGrammarJan02
import ActualExplicitOwnerSelectionTraceJan02
import ActualExplicitAbsoluteAssignmentLabelsJan02

/-! Finite potential local trace carrier at the ACTUAL chosen
original stage truncation, before primary selection.
No image of globally admissible configurations, choices or
numeric nonzero tests. Local physical source reconstruction
determines validity later and kills only locally absent leaves.
The finite placeholder grammar is intentionally a superset;
the physical local source checks must recover exactly one
canonical code per true original intrinsic trace. -/
namespace Step17Source.Occupied.IntrinsicStageJan02
open Step17Source.Occupied.Marked
noncomputable section
variable {Seed K Ticket Exp FineSite FineLink CoarseSite CoarseLink Read Basis Mark AbsLabel Region:Type*}
 [Fintype Seed][DecidableEq Seed][DecidableEq K][DecidableEq Ticket]
 [Fintype Exp][DecidableEq Exp]
 [Fintype FineSite][DecidableEq FineSite][Fintype FineLink][DecidableEq FineLink]
 [Fintype CoarseSite][DecidableEq CoarseSite][Fintype CoarseLink][DecidableEq CoarseLink]
 [Fintype Read][DecidableEq Read][Fintype Basis][Fintype Mark][Fintype AbsLabel]
local notation "Key"=>Finset Seed⊕(K⊕(Option Ticket⊕(Exp×ℕ)))
variable (cut:Exp→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
local notation "R"=>actualPhysicalCutoffRoster cut Kall Tall (Seed:=Seed)
local notation "Keys"=>{s:Finset Key//s⊆R∧s.Nonempty}
local notation "NL"=>Fintype.card FineLink

/-- The actual fresh original rare argument order is the
default/companion complete distinct active argument
Finset.toList, not an arbitrary extra permutation.
The variant code records the actual raw/principal/companion
selection explicitly. Existing legacy chosen lists need a
separate bounded literal-ordered-list extension. -/
abbrev EGuardCode:Type:=
  Finset FineSite × Finset FineLink × Finset FineLink × Bool × Fin 3 ×
    Finset FineLink × Finset FineLink × Finset FineLink × Finset FineLink
abbrev KGuardCode:Type:=Finset FineSite × Finset FineSite × Finset FineLink
abbrev GuardCode:Type:=Unit⊕(EGuardCode (FineSite:=FineSite)(FineLink:=FineLink)⊕
  KGuardCode (FineSite:=FineSite)(FineLink:=FineLink))

/-- Physical region words are the finite original full
potential degree/path grammar per actual raw owner set;
they need not have any globally legal completion. -/
variable (regionWords:Finset Seed→Finset Region)

def PotentialRegionChoice(k:Key):Type:=
  match k with
  | .inl owner=>Option ↥(regionWords owner)
  | _=>Unit

instance potentialRegionChoiceFinite(k:Key):Fintype (PotentialRegionChoice regionWords k):=by
  cases k with
  | inl owner=>change Fintype (Option ↥(regionWords owner));infer_instance
  | inr _=>change Fintype Unit;infer_instance

/-- Only keys present in the actual potential local subset
carry a source code. This avoids duplicated leaf labels
differing in arbitrary fields on unused global keys.
One first record, actual per-key guard, two finite original
rare ordinal choices, actual potential region word by raw owner.
Per-role activity validity is checked against the true
original role source after local physical reconstruction. -/
abbrev PotentialKeyData (k:Key):Type:=
  Option (Finset Basis×Finset Mark) ×
    GuardCode (FineSite:=FineSite)(FineLink:=FineLink) ×
    Option (Bool×Option (Fin NL)) × Option (Fin NL) ×
    PotentialRegionChoice regionWords k × (Finset CoarseSite×Finset FineLink)

/-- Static finite read and physical support code. Read/Raw/Z
registries are sets only for dependency support; exact ordered
physical words/paths/first records remain separately in the
actual structural source. The actual complete read decoder
must reproduce these exact registries, not choose extra
unread support. Output D is the actual fixed final flag
record inside X (future output predicate checked later). -/
abbrev StaticPhysicalRegistry:Type:=
  Finset CoarseSite × Finset CoarseSite × Finset Read ×
    Finset FineLink × Finset CoarseLink × Finset CoarseLink × Finset (FineLink×Fin 3) ×
    Finset Seed

/-- Finite potential static leaves. The absolute labelled
Wick input roster has finite master physical Path atoms.
Its unique input and target closure/matching checks are
local physical validity, not globally witnessed selection.
The physical target/output support and two held read sets
(current chart and next emitted full flag/history closure)
are part of the exact deterministic source registry. -/
abbrev ActualStaticIntrinsicLeaf:Type:=
  Σs:Keys,(∀k:s.val,PotentialKeyData (CoarseSite:=CoarseSite) regionWords k.val)×
    Finset AbsLabel ×
    StaticPhysicalRegistry (Seed:=Seed)(FineLink:=FineLink)(CoarseSite:=CoarseSite)
      (CoarseLink:=CoarseLink)(Read:=Read)

noncomputable instance actualStaticIntrinsicLeafFinite:
    Fintype (ActualStaticIntrinsicLeaf (FineSite:=FineSite)(FineLink:=FineLink)
      (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)
      (Basis:=Basis)(Mark:=Mark)(AbsLabel:=AbsLabel) cut Kall Tall regionWords):=by
  classical
  letI:Fintype Keys:=
    Fintype.ofEquiv ((R.powerset.filter Finset.Nonempty):Type) {
      toFun:=fun s=>⟨s.val,Finset.mem_powerset.mp (Finset.mem_filter.mp s.property).1,
        (Finset.mem_filter.mp s.property).2⟩
      invFun:=fun s=>⟨s.val,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr s.property.1,s.property.2⟩⟩
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl }
  unfold ActualStaticIntrinsicLeaf
  infer_instance

variable (s:ActualStaticIntrinsicLeaf (FineSite:=FineSite)(FineLink:=FineLink)
  (CoarseSite:=CoarseSite)(CoarseLink:=CoarseLink)(Read:=Read)
  (Basis:=Basis)(Mark:=Mark)(AbsLabel:=AbsLabel) cut Kall Tall regionWords)

/-- One actual fixed full-stage rank order restricted to
this potential local key set. No ordering of globally
admitted outside keys or comparison of numerical values. -/
def actualStaticIntrinsicKeyOrder:List s.1.val:=
  (Finset.univ:Finset s.1.val).toList.mergeSort
    (fun a b=>actualPhysicalRank R a.val≤actualPhysicalRank R b.val)

end
end Step17Source.Occupied.IntrinsicStageJan02
