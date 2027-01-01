import ActualOldRatioActualSelectedProjectedGraphQuotient432
import ActualOldRatioOriginalPhysicalChainLabels432

/-! Same actual selected graph occurrence roster with
only current ratio keys grouped by their fixed physical
ordered ratio-chain key. All other actual roles stay
distinct singleton keys. The quotient records precisely
which actual ratio blocks are NONEMPTY, no change of
original selected physical graph support. The complete
actual selected key decoder to this sum remains a
named structural receipt. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Base Ratio Block X:Type}
 [DecidableEq Base][DecidableEq Ratio][DecidableEq Block][DecidableEq X]
variable (B:Finset Base)(S:Finset Ratio)(q:Ratio→Block)

abbrev ActualOldRatioSelectedExpanded432:Type:=
  {b:Base//b∈B}⊕{r:Ratio//r∈S}

abbrev ActualOldRatioSelectedCompressed432:Type:=
  {b:Base//b∈B}⊕{r:Block//r∈S.image q}

def actualOldRatioSelectedBlockQuotient432:
    ActualOldRatioSelectedExpanded432 B S→ActualOldRatioSelectedCompressed432 B S q
  | .inl b=>.inl b
  | .inr r=>.inr ⟨q r.val,Finset.mem_image.mpr ⟨r.val,r.property,rfl⟩⟩

theorem actualOldRatioSelectedBlockQuotientSurj432:
    Function.Surjective (actualOldRatioSelectedBlockQuotient432 B S q):=by
  rintro (b|r)
  · exact ⟨.inl b,rfl⟩
  · obtain ⟨k,hk,he⟩:=Finset.mem_image.mp r.property
    exact ⟨.inr ⟨k,hk⟩,congrArg Sum.inr (Subtype.ext he)⟩

variable (baseSupport:Base→Finset X)(ratioSupport:Ratio→Finset X)(blockSupport:Block→Finset X)
variable (hSupport:∀r∈S,ratioSupport r=blockSupport(q r))
variable (hNonempty:∀r∈S,(blockSupport(q r)).Nonempty)

def actualOldRatioExpandedSupport432:
    ActualOldRatioSelectedExpanded432 B S→Finset X
  | .inl b=>baseSupport b.val
  | .inr r=>ratioSupport r.val

def actualOldRatioCompressedSupport432:
    ActualOldRatioSelectedCompressed432 B S q→Finset X
  | .inl b=>baseSupport b.val
  | .inr r=>blockSupport r.val

theorem actualOldRatioSelectedBlockSupportEq432(k:ActualOldRatioSelectedExpanded432 B S):
    actualOldRatioExpandedSupport432 B S baseSupport ratioSupport k=
      actualOldRatioCompressedSupport432 B S q baseSupport blockSupport
        (actualOldRatioSelectedBlockQuotient432 B S q k):=by
  cases k with
  | inl b=>rfl
  | inr r=>exact hSupport r.val r.property

theorem actualOldRatioSelectedBlockDuplicateNonempty432
    (i j:ActualOldRatioSelectedExpanded432 B S)
    (he:actualOldRatioSelectedBlockQuotient432 B S q i=
      actualOldRatioSelectedBlockQuotient432 B S q j)(hne:i≠j):
    (actualOldRatioCompressedSupport432 B S q baseSupport blockSupport
      (actualOldRatioSelectedBlockQuotient432 B S q i)).Nonempty:=by
  cases i <;> cases j
  · cases he;exact False.elim (hne rfl)
  · cases he
  · cases he
  · exact hNonempty _ (by assumption)

theorem actualOldRatioSelectedBlockOverlapReach432
    (i j:ActualOldRatioSelectedExpanded432 B S):
    actualOldPhysicalOverlapReach432 (actualOldRatioExpandedSupport432 B S baseSupport ratioSupport) i j↔
      actualOldPhysicalOverlapReach432 (actualOldRatioCompressedSupport432 B S q baseSupport blockSupport)
        (actualOldRatioSelectedBlockQuotient432 B S q i)
        (actualOldRatioSelectedBlockQuotient432 B S q j):=
  actualOldPhysicalOverlapQuotientReachIff432
    (actualOldRatioSelectedBlockQuotient432 B S q)
    (actualOldRatioExpandedSupport432 B S baseSupport ratioSupport)
    (actualOldRatioCompressedSupport432 B S q baseSupport blockSupport)
    (actualOldRatioSelectedBlockSupportEq432 B S q baseSupport ratioSupport blockSupport hSupport)
    (actualOldRatioSelectedBlockQuotientSurj432 B S q)
    (actualOldRatioSelectedBlockDuplicateNonempty432 B S q baseSupport blockSupport hNonempty) i j

/-- EXACT same quotient graph for all nonempty selected
color-subsets with the SAME set of physical block labels.
This statement does not equate the original expanded
numerical coefficient or individual Mayer factor. -/
variable (S':Finset Ratio)(hImage:S.image q=S'.image q)
def actualOldRatioSelectedCompressedEquiv432:
    ActualOldRatioSelectedCompressed432 B S q≃ActualOldRatioSelectedCompressed432 B S' q:=
  Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun k=>by rw [hImage]))

theorem actualOldRatioSelectedCompressedSupportEq432(k:ActualOldRatioSelectedCompressed432 B S q):
    actualOldRatioCompressedSupport432 B S' q baseSupport blockSupport
      (actualOldRatioSelectedCompressedEquiv432 B S q S' hImage k)=
      actualOldRatioCompressedSupport432 B S q baseSupport blockSupport k:=by
  cases k <;> rfl

end
end Step17Source.Occupied.Marked
