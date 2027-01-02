import ActualIntrinsicStaticLeafCarrierJan02
import ActualOldPhysicalReadToken432
import ActualIntrinsicReferencePotentialRegionGrammarJan02

/-! Bind static finite potential leaf carrier to actual
native physical read tokens, actual W master finite path
atoms and actual original finite region grammar. No global
primary witness or preselected field in the carrier. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.IntrinsicStageJan02
open Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRecordPathAssignments851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "ReadCode"=>Link N.val⊕(Link N.val⊕(Link N.val⊕(Link M.val⊕(Site N.val⊕Site M.val))))

/-- Complete original six typed physical dependency reads,
including site tokens distinct from numerical link reads. -/
def actualIntrinsicPhysicalReadEquivJan02:Read≃ReadCode where
  toFun
    | .raw e=>.inl e
    | .column e=>.inr (.inl e)
    | .incoming e=>.inr (.inr (.inl e))
    | .coarse e=>.inr (.inr (.inr (.inl e)))
    | .fineSite x=>.inr (.inr (.inr (.inr (.inl x))))
    | .coarseSite x=>.inr (.inr (.inr (.inr (.inr x))))
  invFun
    | .inl e=>.raw e
    | .inr (.inl e)=>.column e
    | .inr (.inr (.inl e))=>.incoming e
    | .inr (.inr (.inr (.inl e)))=>.coarse e
    | .inr (.inr (.inr (.inr (.inl x))))=>.fineSite x
    | .inr (.inr (.inr (.inr (.inr x))))=>.coarseSite x
  left_inv:=by intro t;cases t <;> rfl
  right_inv:=by intro t;rcases t with a|a|a|a|a|a <;> rfl

local instance : Fintype Read:=
  Fintype.ofEquiv ReadCode (actualIntrinsicPhysicalReadEquivJan02 (N:=N)(M:=M)).symm
local instance : DecidableEq Read:=Classical.decEq _

variable {Key I E K Ticket Mark:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype E][DecidableEq E]
 [DecidableEq K][DecidableEq Ticket][Fintype Mark][LinearOrder Mark]
local notation "FS"=>Slot N.val
local notation "NS"=>Slot M.val
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
local instance : DecidableEq RawSeed:=Classical.decEq _
variable [LinearOrder FS][LinearOrder (SignedSlot FS)]
  [LinearOrder NS][LinearOrder (SignedSlot NS)]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
variable (W0:ActualOldResolvedWick432 N M Read)
local notation "OP"=>(actualOldResolvedOpen432 N M W0).bank
local notation "CP"=>(actualOldResolvedPair432 N M W0).bank
local notation "AbsLabel"=>ActualExplicitAbsoluteSlotLabelJan02 OP CP
local instance (i:ActualSlots FS)(o:SignedSlot NS):Fintype (OP.Path i o):=OP.finite i o
local instance (i j:ActualSlots FS):Fintype (CP.Path i j):=CP.finite i j
local instance : Fintype AbsLabel:=by unfold ActualExplicitAbsoluteSlotLabelJan02 ActualExplicitAbsoluteChoiceJan02;infer_instance
variable (D SLog:PathMatrix NS NS)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:NS,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:NS,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local notation "Exp"=>ActualStageExponentKey D SLog E
local instance : DecidableEq Exp:=Classical.decEq _
variable (cut:Exp→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
variable (R d ad bare tail:ℕ)
local notation "slotRef"=>actualOldCenteredFineSlotEquiv432 N T.common.spinStep.L T.common.cutF
local notation "Regions"=>actualIntrinsicReferencePotentialRegionWordsJan02
  (ActualIntrinsicRegionSignPathJan02 T) (ActualIntrinsicRegionGraphPathJan02 T prior)
  (fun i j=>actualIntrinsicReferenceSignKeepJan02 T R d (slotRef i).1 (slotRef j).1)
  (fun i j=>actualIntrinsicReferenceGraphKeepJan02 T prior R d (slotRef i).1 (slotRef j).1)
  ad bare tail

/-- ACTUAL native finite potential leaf type. All labels
come from literal original stage cut/physical key, finite
actual W master paths and actual fixed region grammar.
No outside admitted branch is needed to construct it. -/
abbrev ActualIntrinsicStaticNativeLeafJan02:Type:=
  ActualStaticIntrinsicLeaf (Seed:=RawSeed)(FineSite:=Site N.val)
    (FineLink:=Link N.val)(CoarseSite:=NativeSite M.val)(CoarseLink:=Link M.val)
    (Read:=Read)(Basis:=SignedSlot FS)(Mark:=Mark)(AbsLabel:=AbsLabel) cut Kall Tall Regions

instance actualIntrinsicStaticNativeLeafFiniteJan02:
    Fintype (ActualIntrinsicStaticNativeLeafJan02 (Mark:=Mark) T prior W0 D SLog cut Kall Tall R d ad bare tail):=by
  unfold ActualIntrinsicStaticNativeLeafJan02
  infer_instance

end
end Step17Source.Occupied.Marked
