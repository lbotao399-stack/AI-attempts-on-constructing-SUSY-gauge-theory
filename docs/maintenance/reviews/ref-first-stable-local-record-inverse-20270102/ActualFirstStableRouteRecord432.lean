import ActualFirstWholePreUsed432

/-! Stable actual physical route/source labels across different
outside completions. No numeric value, global Fin slot offset,
remaining tail of basis split, or global multiplicity function is
part of a local record identity. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948
variable {K Out:Type*}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
/-- Same dependent path, partner is a stable physical source key
not a global position in the selected three-list word. Accept is Unit. -/
abbrev FirstStableRoute432(k:K):Type:=
  (Σ o:Out,O.Path k o) ⊕ ((Σ j:K,C.Path k j) ⊕ Unit)

def firstStableRouteEncode432(i:Fin n)(d:ActualWickPhysicalChoice key O C i):
    FirstStableRoute432 O C (key i):=
  match d with
  | .inl p=>.inl p
  | .inr (.inl p)=>.inr (.inl ⟨key p.1,p.2⟩)
  | .inr (.inr p)=>.inr (.inr p)

def firstStableRouteLocal432 {k:K}(d:FirstStableRoute432 O C k):Prop:=
  match d with
  | .inr (.inl p)=>p.1∈Set.range key
  | _=>True

def firstStableRouteDecode432(i:Fin n)(d:FirstStableRoute432 O C (key i))
    (h:firstStableRouteLocal432 key O C d):ActualWickPhysicalChoice key O C i:=by
  rcases d with p|p
  · exact .inl p
  rcases p with p|p
  · rcases p with ⟨j,q⟩
    have hj:j∈Set.range key:=h
    let a:=Classical.choose hj
    have ha:key a=j:=Classical.choose_spec hj
    exact .inr (.inl ⟨a,cast (congrArg (C.Path (key i)) ha.symm) q⟩)
  · exact .inr (.inr p)

variable {E Seed Ex Optional:Type*}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq Ex][DecidableEq Optional]
variable (mult:E→ℕ)(Bset:Finset Seed)(Kset:Finset Ex)(Oset:Finset Optional)
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset Oset
/-- Original copied keys carry their physical exponent key and
copy number, not the global multiplicity outside this component. -/
abbrev FirstStableOldKey432:=Seed⊕(Ex⊕(Optional⊕(E×ℕ)))

def firstStableOldKey432(k:ActualSelectedGasKey Bank):
    FirstStableOldKey432 (E:=E)(Seed:=Seed)(Ex:=Ex)(Optional:=Optional):=
  match k.1 with
  | .inl b=>.inl b
  | .inr (.inl a)=>.inr (.inl a)
  | .inr (.inr (.inl o))=>.inr (.inr (.inl o))
  | .inr (.inr (.inr ⟨e,i⟩))=>.inr (.inr (.inr (e,i.val)))

variable (m:ℕ)
local notation "MarkBank"=>actualWickAugmentedBank Bank m
local notation "Aug"=>actualWickAugmentedBank MarkBank n
/-- Stable raw external position distinct from step-internal
source route. The latter uses the actual tagged physical slot. -/
def firstStableAugmentedKey432(q:ActualSelectedGasKey Aug):
    (FirstStableOldKey432 (E:=E)(Seed:=Seed)(Ex:=Ex)(Optional:=Optional)⊕Fin m)⊕K:=
  match actualWickAugmentedDecode MarkBank n q with
  | .inr i=>.inr (key i)
  | .inl a=>match actualWickAugmentedDecode Bank m a with
    | .inr j=>.inl (.inr j)
    | .inl b=>.inl (.inl (firstStableOldKey432 mult Bset Kset Oset b))

end Step17Source.Occupied.Marked.OlderReferenceFirst
