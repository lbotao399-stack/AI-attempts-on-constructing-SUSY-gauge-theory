import ActualOccupiedIncomingRegularCopies432
import ActualOldRatioSelectedBlockRosterQuotient432

/-! Literal original occupied selected roster: the true numbered
incoming E/graph/log copies, required B/K and nonratio optional
keys remain distinct singletons. Only actual selected ratio
optional keys are isolated via their existing ticket injection.
No new gas vertices and no independent shape. The tracked original
selected key syntax is actualGasSelectedBank (public packet229).
Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {E Seed K Optional Ratio:Type}[Fintype E][DecidableEq E]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional][DecidableEq Ratio]
variable (mult:E→ℕ)(B:Finset Seed)(Ks:Finset K)
variable (O:Finset Optional)(S:Finset Ratio)(ticket:Ratio↪Optional)
local notation "OB"=>O∪S.image ticket
local notation "Base"=>actualOccupiedSelectedBank mult B Ks O
local notation "Full"=>actualOccupiedSelectedBank mult B Ks OB
local notation "Old"=>ActualSelectedGasKey Base
local notation "Key"=>ActualSelectedGasKey Full
variable (hDisjoint:Disjoint O (S.image ticket))

def actualOldRatioLiteralOldKey432(i:Old):Key:=by
  classical
  rcases i with ⟨i,hi⟩
  rcases i with b|(k|(o|q))
  · exact ⟨.inl b,by simpa [actualGasSelectedBank,actualOccupiedSelectedBank] using hi⟩
  · exact ⟨.inr (.inl k),by simpa [actualGasSelectedBank,actualOccupiedSelectedBank] using hi⟩
  · have ho:o∈O:=by simpa [actualGasSelectedBank,actualOccupiedSelectedBank] using hi
    exact ⟨.inr (.inr (.inl o)),by simp [actualGasSelectedBank,actualOccupiedSelectedBank,ho]⟩
  · exact ⟨.inr (.inr (.inr q)),by simp [actualGasSelectedBank,actualOccupiedSelectedBank]⟩

theorem actualOldRatioLiteralOldKey_val432(i:Old):
    (actualOldRatioLiteralOldKey432 mult B Ks O S ticket i).val=i.val:=by
  rcases i with ⟨i,hi⟩
  rcases i with b|(k|(o|q)) <;> rfl

def actualOldRatioLiteralRatioKey432(i:S):Key:=by
  classical
  exact ⟨.inr (.inr (.inl (ticket i.val))),by
    simp [actualGasSelectedBank,actualOccupiedSelectedBank,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩]⟩

def actualOldRatioLiteralRosterJoin432:Old⊕S→Key
  | .inl i=>actualOldRatioLiteralOldKey432 mult B Ks O S ticket i
  | .inr i=>actualOldRatioLiteralRatioKey432 mult B Ks O S ticket i

theorem actualOldRatioLiteralRosterJoinInj432:
    Function.Injective (actualOldRatioLiteralRosterJoin432 mult B Ks O S ticket):=by
  classical
  rintro (i|i) (j|j) h
  · apply congrArg Sum.inl
    apply Subtype.ext
    simpa only [actualOldRatioLiteralRosterJoin432,actualOldRatioLiteralOldKey_val432] using congrArg Subtype.val h
  · have hv:i.val=.inr (.inr (.inl (ticket j.val))):=by
      simpa [actualOldRatioLiteralRosterJoin432,actualOldRatioLiteralOldKey_val432,
        actualOldRatioLiteralRatioKey432] using congrArg Subtype.val h
    have ho:ticket j.val∈O:=by
      simpa [hv,actualGasSelectedBank,actualOccupiedSelectedBank] using i.property
    exact False.elim ((Finset.disjoint_left.mp hDisjoint) ho
      (Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩))
  · have hv:j.val=.inr (.inr (.inl (ticket i.val))):=by
      simpa [actualOldRatioLiteralRosterJoin432,actualOldRatioLiteralOldKey_val432,
        actualOldRatioLiteralRatioKey432] using congrArg Subtype.val h.symm
    have ho:ticket i.val∈O:=by
      simpa [hv,actualGasSelectedBank,actualOccupiedSelectedBank] using j.property
    exact False.elim ((Finset.disjoint_left.mp hDisjoint) ho
      (Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩))
  · apply congrArg Sum.inr
    apply Subtype.ext
    exact ticket.injective (by
      simpa [actualOldRatioLiteralRosterJoin432,actualOldRatioLiteralRatioKey432] using congrArg Subtype.val h)

theorem actualOldRatioLiteralRosterJoinSurj432:
    Function.Surjective (actualOldRatioLiteralRosterJoin432 mult B Ks O S ticket):=by
  classical
  rintro ⟨i,hi⟩
  rcases i with b|(k|(o|q))
  · exact ⟨.inl ⟨.inl b,by simpa [actualGasSelectedBank,actualOccupiedSelectedBank] using hi⟩,rfl⟩
  · exact ⟨.inl ⟨.inr (.inl k),by simpa [actualGasSelectedBank,actualOccupiedSelectedBank] using hi⟩,rfl⟩
  · have ho:o∈O ∪ S.image ticket:=by simpa [actualGasSelectedBank,actualOccupiedSelectedBank] using hi
    rcases Finset.mem_union.mp ho with ho|ho
    · exact ⟨.inl ⟨.inr (.inr (.inl o)),by simp [actualGasSelectedBank,actualOccupiedSelectedBank,ho]⟩,rfl⟩
    · obtain ⟨q,hq,hq'⟩:=Finset.mem_image.mp ho
      exact ⟨.inr ⟨q,hq⟩,Subtype.ext (by simp [actualOldRatioLiteralRosterJoin432,actualOldRatioLiteralRatioKey432,hq'])⟩
  · exact ⟨.inl ⟨.inr (.inr (.inr q)),by simp [actualGasSelectedBank,actualOccupiedSelectedBank]⟩,rfl⟩

def actualOldRatioLiteralRosterEquiv432:Old⊕S≃Key:=
  Equiv.ofBijective _ ⟨actualOldRatioLiteralRosterJoinInj432 mult B Ks O S ticket hDisjoint,
    actualOldRatioLiteralRosterJoinSurj432 mult B Ks O S ticket⟩

/-- Every actual numbered incoming copy in the full roster is
the SAME base copy through the actual roster equivalence. -/
theorem actualOldRatioLiteralIncomingCopy432(e:E)(i:Fin(mult e)):
    actualOldRatioLiteralRosterEquiv432 mult B Ks O S ticket hDisjoint
      (.inl (actualIncomingCopyKey mult B Ks O e i))=
      actualIncomingCopyKey mult B Ks OB e i:=by
  apply Subtype.ext
  rfl

end
end Step17Source.Occupied.Marked
