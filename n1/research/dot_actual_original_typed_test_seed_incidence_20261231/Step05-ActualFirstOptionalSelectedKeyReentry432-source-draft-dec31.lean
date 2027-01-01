import ActualFirstOptionalVariantRootSelection432
import ActualFirstUnmarkedOldScalarFactorComponent432
import Mathlib.Tactic

/-! Actual selected original optional physical key/variant labels
re-enter the numbered occupied old scalar list through its existing
S⊕Rat key roster. No additional absent factor or per-variant choice.
The underlying actual physical Key/Variant family and numerical h
registration remain explicit; do not use primary E variants twice
when a startup E key is already numbered in Old. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {Key Rat Z:Type}[Fintype Key][DecidableEq Key][DecidableEq Rat]
variable {Variant:Key→Type*}[∀k,Fintype (Variant k)]
variable (choice:∀k,Option (Variant k))

abbrev ActualPhysicalOptionalLabel432:=Σk:Key,Variant k

/-- Exact image of original selected keys, via existing proved
injective chosen variant label map. -/
def actualPhysicalSelectedOptionalLabels432:
    Finset (ActualPhysicalOptionalLabel432 (Key:=Key) (Variant:=Variant)):=by
  classical
  exact Finset.univ.map (actualFirstSelectedVariantLabel432 choice)

def actualPhysicalOptionalSumRoster432 (rat:Finset Rat):
    Finset (ActualPhysicalOptionalLabel432 (Key:=Key) (Variant:=Variant)⊕Rat):=by
  classical
  exact (actualPhysicalSelectedOptionalLabels432 choice).map ⟨Sum.inl,Sum.inl_injective⟩∪
    rat.map ⟨Sum.inr,Sum.inr_injective⟩

/-- Numerical value at exact selected labeled variant, not a new
lookup on a reduced/renumbered domain. -/
def actualPhysicalOptionalScalar432 (h:∀k,Variant k→Z→ℂ)
    (z:Z)(p:ActualPhysicalOptionalLabel432 (Key:=Key) (Variant:=Variant)):ℂ:=
  h p.1 p.2 z

theorem actualPhysicalSelectedOptionalLabels_mem432
    (p:ActualPhysicalOptionalLabel432 (Key:=Key) (Variant:=Variant)):
    p∈actualPhysicalSelectedOptionalLabels432 choice↔
      ∃k:ActualFirstSelectedOptionalKey432 choice,
        actualFirstSelectedVariantLabel432 choice k=p:=by
  classical
  simp [actualPhysicalSelectedOptionalLabels432]

theorem actualPhysicalOptionalSumRoster_inl432 (rat:Finset Rat)
    (p:ActualPhysicalOptionalLabel432 (Key:=Key) (Variant:=Variant)):
    Sum.inl p∈actualPhysicalOptionalSumRoster432 choice rat↔
      p∈actualPhysicalSelectedOptionalLabels432 choice:=by
  classical
  simp [actualPhysicalOptionalSumRoster432]

theorem actualPhysicalOptionalSumRoster_inr432 (rat:Finset Rat)(p:Rat):
    Sum.inr p∈actualPhysicalOptionalSumRoster432 choice rat↔p∈rat:=by
  classical
  simp [actualPhysicalOptionalSumRoster432]

/-- Same finite scalar product as actual original complete selected
choice, without evaluating an absent branch or duplicating variants. -/
theorem actualPhysicalOptionalSelectedProduct432 (h:∀k,Variant k→Z→ℂ)(z:Z):
    (∏p∈actualPhysicalSelectedOptionalLabels432 choice,actualPhysicalOptionalScalar432 h z p)=
      ∏k,actualOptionalVariantValue (fun k v=>h k v z) k (choice k):=by
  classical
  rw [actualOptionalSelectedProduct]
  unfold actualPhysicalSelectedOptionalLabels432
  rw [Finset.prod_map]
  -- identify the subtype product of selected keys with its underlying
  -- physical Finset, using exact own chosen variant value.
  apply Finset.prod_bij (fun k _=>k.1)
  · intro k hk
    exact k.2
  · intro k hk
    unfold actualPhysicalOptionalScalar432 actualFirstSelectedVariantLabel432
    have hSome:(choice k.1).isSome:=by simpa [actualOptionalSelectedKeys] using k.2
    cases he:choice k.1 with
    | none=>simp [he] at hSome
    | some v=>simp [actualFirstSelectedVariant432,actualOptionalVariantValue,he]
  · intro k hk l hl he
    exact Subtype.ext he
  · intro k hk
    exact ⟨⟨k,hk⟩,Finset.mem_univ _,rfl⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalOptionalSelectedProduct432
