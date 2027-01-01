import ActualOldLaterSelectedPhysicalRoleOutputBasisBank432
import ActualOldSelectedMarkedInputGroups432
import ActualOldSelectedMaskedEmittedBasis432

/-! Construct a common NEXT OUTPUT-basis bank for one
complete original selected finite later physical role roster.
No startup owner-fiber for previously emitted K is assumed. The
input prior prices are per genuine occurrence, mark subset
and basis; the whole comparison word shape and graph basis
prices are common. This is an explicit source bank before
the actual connected support/root and integration prices. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))


variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)

/-- Keep ONE true original external subset chain and its original
I, not the entire collection with equal external cardinal.
The existing actual component admission mask is unchanged on
this group. Every other chain belongs to a different record. -/
def actualOldLaterSelectedGroupMask432
    (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark)):
    ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw:=
  fun I cs j A C d=>
    decide (I=I0 ∧ cs=cs0) && allowed I cs j A C d

theorem actualOldLaterSelectedGroupMask_exact432
    (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C):
    actualOldLaterSelectedGroupMask432 W0 Lw allowed I0 cs0 I cs j A C d=true ↔
      I=I0 ∧ cs=cs0 ∧ allowed I cs j A C d=true:=by
  simp [actualOldLaterSelectedGroupMask432,and_assoc]

/-- One actual group-specific signed source. It is the actual
same selected component read with the literal additional
fixed-chain selector. Its common positive price may remain
unfiltered, never conversely change the signed source. -/
def actualOldLaterSelectedGroupBasisRead432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):ℂ:=
  actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
    (actualOldLaterSelectedGroupMask432 W0 Lw allowed I cs) odd h divisor V I out z

section Activity
variable {Site ReadNext:Type}[DecidableEq Site]

/-- True connected-stage activity from the literal selected
group's already raw unweighted conditional basis record.
The supplied prior record must be generated using the above
fixed-chain mask via actualOldSelectedMaskedEmittedBasis432.
No grouping over different cs before the connected count. -/
def actualOldLaterSelectedGroupActivity432
    (X Dflag:Finset Site)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 I cs)(B:ActualOldEmittedBasisRecord432 M Mark ReadNext):
    ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out):=
  actualOldSelectedIntegratedActivity432 X Dflag I cs h
    (actualOldEmittedExterior432 B.raw I)

theorem actualOldLaterSelectedGroupActivity_count432
    (X Dflag:Finset Site)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 I cs)(B:ActualOldEmittedBasisRecord432 M Mark ReadNext):
    (actualOldLaterSelectedGroupActivity432 X Dflag I cs h B).markedInput=
      actualOldMarkedInputGroups432 cs:=rfl

theorem actualOldLaterSelectedGroupActivity_read432
    (X Dflag:Finset Site)(I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (h:actualOldValidSubsetChain432 I cs)(B:ActualOldEmittedBasisRecord432 M Mark ReadNext)
    (out:Finset Out):
    actualOutputCoefficient out (actualOldLaterSelectedGroupActivity432 X Dflag I cs h B).value=
      B.raw I out:=
  actualOldEmittedExterior_coeff432 B.raw I out

end Activity
end
end Step17Source.Occupied.Marked
