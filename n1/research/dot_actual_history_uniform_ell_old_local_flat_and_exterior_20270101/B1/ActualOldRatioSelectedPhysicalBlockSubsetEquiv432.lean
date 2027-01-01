import ActualOldRatioDegreeTruncationColorComplete432

/-! Exact original selection of arbitrary optional ratio
labels, grouped by the image of the physical ordered-block key.
The empty block means absent label/vertex; each selected block
has one actual nonempty subset. This is a reindex of original
finite numbered label selections, not a new gas law. Source only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Label Block:Type}[DecidableEq Label][DecidableEq Block]
variable (S:Finset Label)(q:Label→Block)(H:Finset Block)

def actualOldRatioFiniteBlockFiber432(b:Block):Finset Label:=S.filter fun l=>q l=b
abbrev ActualOldRatioSelectedImage432:Type:={T:Finset Label//T⊆S∧T.image q=H}
abbrev ActualOldRatioNonemptyBlockChoice432(b:Block):Type:=
  {T:Finset Label//T⊆actualOldRatioFiniteBlockFiber432 S q b∧T.Nonempty}
abbrev ActualOldRatioAllSelectedBlockChoices432:Type:=
  ∀b:H,ActualOldRatioNonemptyBlockChoice432 S q b.val

def actualOldRatioSelectedBlockRestriction432(t:ActualOldRatioSelectedImage432 S q H):
    ActualOldRatioAllSelectedBlockChoices432 S q H:=by
  intro b
  refine ⟨t.val.filter fun l=>q l=b.val,?_,?_⟩
  · intro l hl
    obtain ⟨ht,hq⟩:=Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨t.property.1 ht,hq⟩
  · have hb:b.val∈t.val.image q:=by rw [t.property.2];exact b.property
    obtain ⟨l,hl,he⟩:=Finset.mem_image.mp hb
    exact ⟨l,Finset.mem_filter.mpr ⟨hl,he⟩⟩

def actualOldRatioSelectedBlockUnion432(u:ActualOldRatioAllSelectedBlockChoices432 S q H):
    ActualOldRatioSelectedImage432 S q H:=by
  let T:Finset Label:=Finset.univ.biUnion fun b:H=>(u b).val
  refine ⟨T,?_,?_⟩
  · intro l hl
    obtain ⟨b,_,hl⟩:=Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp ((u b).property.1 hl)).1
  · ext b
    constructor
    · rintro hb
      obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨b,_,hl⟩:=Finset.mem_biUnion.mp hl
      rw [(Finset.mem_filter.mp ((u b).property.1 hl)).2]
      exact b.property
    · intro hb
      obtain ⟨l,hl⟩:=(u ⟨b,hb⟩).property.2
      exact Finset.mem_image.mpr ⟨l,
        Finset.mem_biUnion.mpr ⟨⟨b,hb⟩,Finset.mem_univ _,hl⟩,
        (Finset.mem_filter.mp ((u ⟨b,hb⟩).property.1 hl)).2⟩

def actualOldRatioSelectedBlockSubsetEquiv432:
    ActualOldRatioSelectedImage432 S q H≃ActualOldRatioAllSelectedBlockChoices432 S q H where
  toFun:=actualOldRatioSelectedBlockRestriction432 S q H
  invFun:=actualOldRatioSelectedBlockUnion432 S q H
  left_inv t:=by
    apply Subtype.ext
    ext l
    constructor
    · intro hl
      obtain ⟨b,_,hl⟩:=Finset.mem_biUnion.mp hl
      exact (Finset.mem_filter.mp hl).1
    · intro hl
      have hb:q l∈H:=by rw [←t.property.2];exact Finset.mem_image.mpr ⟨l,hl,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨⟨q l,hb⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hl,rfl⟩⟩
  right_inv u:=by
    funext b
    apply Subtype.ext
    ext l
    constructor
    · intro hl
      obtain ⟨hl,hb⟩:=Finset.mem_filter.mp hl
      obtain ⟨b',_,hl⟩:=Finset.mem_biUnion.mp hl
      have he:b'=b:=Subtype.ext ((Finset.mem_filter.mp ((u b').property.1 hl)).2.symm.trans hb)
      simpa [he] using hl
    · intro hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hl⟩,
        (Finset.mem_filter.mp ((u b).property.1 hl)).2⟩

end
end Step17Source.Occupied.Marked
