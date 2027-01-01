import ActualOldRatioLiteralSelectedGraphBlockMap432
import ActualOldRatioActualSelectedCopyComponent432

/-! Two true original selected ratio subsets with the SAME selected
physical ordered block image have one literal base+block roster.
Every numbered incoming copy maps to the same original base key.
This supplies the actual local copy-count correspondence without
a free roster decoder. Same physical support receipts and same
component anchor remain required. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {E Seed K Optional Ratio Block:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional][DecidableEq Ratio][DecidableEq Block]
variable (mult:E→ℕ)(B:Finset Seed)(Ks:Finset K)(O:Finset Optional)
variable (S S':Finset Ratio)(ticket:Ratio↪Optional)
variable (h:Disjoint O (S.image ticket))(h':Disjoint O (S'.image ticket))
variable (q:Ratio→Block)(hImage:S.image q=S'.image q)
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks (O∪S.image ticket)
local notation "Full'"=>actualOccupiedSelectedBank mult B Ks (O∪S'.image ticket)
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
local notation "Key'"=>ActualSelectedGasKey Full'
local notation "Compressed"=>Old⊕{b:Block//b∈S.image q}
local notation "Compressed'"=>Old⊕{b:Block//b∈S'.image q}
local notation "p"=>actualOldRatioLiteralBlockMap432 mult B Ks O S ticket h q
local notation "p'"=>actualOldRatioLiteralBlockMap432 mult B Ks O S' ticket h' q

def actualOldRatioCommonLiteralCompressedEquiv432:Compressed'≃Compressed:=
  Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (fun b=>by rw [hImage]))

local notation "e"=>actualOldRatioCommonLiteralCompressedEquiv432 mult B Ks O S S' q hImage

def actualOldRatioCommonLiteralOtherMap432(i:Key'):Compressed:=e (p' i)

theorem actualOldRatioCommonLiteralIncoming432(a:E)(i:Fin(mult a)):
    p(actualIncomingCopyKey mult B Ks (O∪S.image ticket) a i)=
      actualOldRatioCommonLiteralOtherMap432 mult B Ks O S S' ticket h' q hImage
        (actualIncomingCopyKey mult B Ks (O∪S'.image ticket) a i):=by
  unfold actualOldRatioCommonLiteralOtherMap432
  rw [actualOldRatioLiteralBlockMapCopy432,actualOldRatioLiteralBlockMapCopy432]
  rfl

theorem actualOldRatioCommonLiteralOtherMapSurj432:
    Function.Surjective (actualOldRatioCommonLiteralOtherMap432 mult B Ks O S S' ticket h' q hImage):=
  e.surjective.comp (actualOldRatioLiteralBlockMapSurj432 mult B Ks O S' ticket h' q)

variable {N M:ℕ+}(L:ℕ)(cut:Paper.Lattice N)
variable (D:Key→ActualOutputDecoratedRead N M)
variable (D':Key'→ActualOutputDecoratedRead N M)
variable (R0:Old→ActualOutputDecoratedRead N M)
variable (RB:{b:Block//b∈S.image q}→ActualOutputDecoratedRead N M)
local notation "Dc"=>actualOldRatioLiteralCompressedRead432 mult B Ks O S q R0 RB
local notation "p1"=>actualOldRatioCommonLiteralOtherMap432 mult B Ks O S S' ticket h' q hImage
variable (hD:∀i,projectedDecoratedSupport N M L cut (D i)=
    projectedDecoratedSupport N M L cut (Dc(p i)))
variable (hD':∀i,projectedDecoratedSupport N M L cut (D' i)=
    projectedDecoratedSupport N M L cut (Dc(p1 i)))
variable (hNonempty:∀b:{b:Block//b∈S.image q},
    (projectedDecoratedSupport N M L cut (RB b)).Nonempty)

theorem actualOldRatioCommonLiteralOtherDuplicate432(i j:Key')(he:p1 i=p1 j)(hne:i≠j):
    (projectedDecoratedSupport N M L cut (Dc(p1 i))).Nonempty:=by
  let RB':{b:Block//b∈S'.image q}→ActualOutputDecoratedRead N M:=
    fun b=>RB ⟨b.val,by simpa [hImage] using b.property⟩
  have hB':∀b:{b:Block//b∈S'.image q},
      (projectedDecoratedSupport N M L cut (RB' b)).Nonempty:=fun b=>hNonempty _
  have hp:p' i=p' j:=e.injective he
  have hb:=actualOldRatioLiteralBlockDuplicateNonempty432 mult B Ks O S' ticket h' q
    L cut D' R0 RB' hB' i j hp hne
  cases hh:p' i with
  | inl a=>simpa [actualOldRatioCommonLiteralOtherMap432,hh,actualOldRatioLiteralCompressedRead432,
      actualOldRatioCommonLiteralCompressedEquiv432] using hb
  | inr b=>simpa [actualOldRatioCommonLiteralOtherMap432,hh,actualOldRatioLiteralCompressedRead432,
      actualOldRatioCommonLiteralCompressedEquiv432,RB'] using hb

variable (u:Key)(u':Key')(hu:p u=p1 u')

theorem actualOldRatioCommonLiteralCopyComponent432(a:E)(i:Fin(mult a)):
    (actualPhysicalComponentOf N M L cut Full D
      (actualIncomingCopyKey mult B Ks (O∪S.image ticket) a i)=
        actualPhysicalComponentOf N M L cut Full D u)↔
      (actualPhysicalComponentOf N M L cut Full' D'
      (actualIncomingCopyKey mult B Ks (O∪S'.image ticket) a i)=
        actualPhysicalComponentOf N M L cut Full' D' u'):=
  actualOldRatioActualSelectedCopyComponent432 mult N M L cut B Ks
    (O∪S.image ticket) (O∪S'.image ticket) D D' Dc p p1
    (actualOldRatioLiteralBlockMapSurj432 mult B Ks O S ticket h q)
    (actualOldRatioCommonLiteralOtherMapSurj432 mult B Ks O S S' ticket h' q hImage)
    hD hD'
    (actualOldRatioLiteralBlockDuplicateNonempty432 mult B Ks O S ticket h q
      L cut D R0 RB hNonempty)
    (actualOldRatioCommonLiteralOtherDuplicate432 mult B Ks O S S' ticket h' q hImage L cut
      D' R0 RB hNonempty)
    u u' hu
    (actualOldRatioCommonLiteralIncoming432 mult B Ks O S S' ticket h h' q hImage) a i

end
end Step17Source.Occupied.Marked
