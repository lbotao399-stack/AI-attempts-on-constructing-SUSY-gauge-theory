import ActualOccupiedFeasibleSelection432

/-! Stable selected occupied keys across finite multiplicity cutoffs.
An incoming exponent copy retains its NATURAL occurrence number,
rather than its dependent Fin type. Actual mandatory B key is already a
raw seed member set. A local integrated coefficient must also retain
the complete branch/query/read record: identical raw keys alone do
not prove equality of coefficients across different completions.
Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
variable {E Seed K Optional:Type*}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "S" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey S

abbrev ActualStableOccupiedKey (E Seed K Optional:Type*) :=
  Seed⊕(K⊕(Optional⊕(E×ℕ)))

def actualEraseOccupiedMultiplicityBound :
    ActualGasFactorKey Seed K (ActualOccupiedOptionalKey (Optional:=Optional) mult) →
      ActualStableOccupiedKey E Seed K Optional
  | .inl b=>.inl b
  | .inr (.inl k)=>.inr (.inl k)
  | .inr (.inr (.inl o))=>.inr (.inr (.inl o))
  | .inr (.inr (.inr ⟨e,i⟩))=>.inr (.inr (.inr (e,i.val)))

theorem actualEraseOccupiedMultiplicityBound_injective:
    Function.Injective (actualEraseOccupiedMultiplicityBound
      (Seed:=Seed)(K:=K)(Optional:=Optional) mult):=by
  intro a b h
  cases a <;> cases b <;> simp_all [actualEraseOccupiedMultiplicityBound]
  case inr.inr a b =>
    cases a <;> cases b <;> simp_all [actualEraseOccupiedMultiplicityBound]
    case inr.inr a b =>
      cases a <;> cases b <;> simp_all [actualEraseOccupiedMultiplicityBound]
      case inr.inr a b =>
        obtain ⟨e,i⟩:=a
        obtain ⟨f,j⟩:=b
        simp only [actualEraseOccupiedMultiplicityBound,Sum.inr.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,h⟩:=h
        have hi:i=j:=Fin.ext h
        subst j
        rfl

def actualStableOccupiedKey (k:Key):ActualStableOccupiedKey E Seed K Optional:=
  actualEraseOccupiedMultiplicityBound mult k.val

theorem actualStableOccupiedKey_injective:
    Function.Injective (actualStableOccupiedKey mult Bset Kset O):=by
  intro a b h
  exact Subtype.ext (actualEraseOccupiedMultiplicityBound_injective mult h)

variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (D:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN S D)

def actualStableComponentMemberSet:Finset (ActualStableOccupiedKey E Seed K Optional):=
  c.val.image (actualStableOccupiedKey mult Bset Kset O)

/-- Every individual literal selected record, including repetitions
with coincident numerical weight, remains in the stable local label. -/
theorem actualStableComponentMemberSet_card:
    (actualStableComponentMemberSet mult Bset Kset O N M L cutN D c).card=c.val.card:=by
  classical
  exact Finset.card_image_of_injective _ (actualStableOccupiedKey_injective mult Bset Kset O)

/-- Complete projected local support attached to the stable member
set; the branch's own complete fine/output reads are retained too.
No equality of integrals follows just from these raw IDs. -/
def actualStableComponentReadBank:
    Finset (ActualStableOccupiedKey E Seed K Optional × ActualOutputDecoratedRead N M):=by
  classical
  exact c.val.image (fun k=>(actualStableOccupiedKey mult Bset Kset O k,D k))

theorem actualStableComponentReadBank_card:
    (actualStableComponentReadBank mult Bset Kset O N M L cutN D c).card=c.val.card:=by
  classical
  apply Finset.card_image_of_injective
  intro a b h
  exact actualStableOccupiedKey_injective mult Bset Kset O (congrArg Prod.fst h)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualStableComponentMemberSet_card
#print axioms Step17Source.Occupied.HardTwo.actualStableComponentReadBank_card
