import ActualFirstLiteralAssignmentRouteReads432

/-! Actual first direct finite Wick/assignment path read caller.
No independent numerical path reader or new route coefficient.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListOpenPairPaths851
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualWickOrderedRecords851
variable {N M:ℕ+}{FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(wave:ℂ)
variable (tree:ActualStationaryPaperTree (N*2))(lower:ℤ)(lo hi:ℝ)
local notation "Z" => A.used→ℝ
local notation "Read" => ActualFirstPhysicalRead432 N M
local notation "rw" => actualFirstReadW432 N M cutF
local notation "rx" => actualFirstReadX432 N M cutF
local notation "rv" => actualFirstReadVs432 N M cutF
local notation "rc" => actualFirstReadUs432 N M cutC
local notation "F" => actualFirstVariableCorrectedLiteralReadWick432 A step.L (step.J-1) step.hL
  cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a wave
local notation "G" => actualFirstDirectCorrectedMeasuredGraphBank432 A step hNM cutF cutC
  U gf gc CF CC fitF fitC aF aC d0 χ forest η K a rw rx rc wave tree lower
local notation "C" => actualFirstCorrectedVariableHeldContour A step.L (step.J-1) step.hL
  cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a rw rx rc wave
local notation "z0" => (0:Z)

variable (keep:ActualFirstDirectPhysicalKeep432 A step hNM cutF cutC U gf gc CF CC fitF fitC
  aF aC d0 χ forest η K a wave tree lower)


local notation "WF" => actualFirstDirectWickFamilies432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep

def actualFirstDirectPplusRead432:LiteralFiniteReads432 WF.Pplus.shape Read:=
  fun i j p=>(F z0).Pplus.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectJRead432:LiteralFiniteReads432 WF.J.shape Read:=
  fun i j p=>(F z0).J.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectPminusRead432:LiteralFiniteReads432 WF.Pminus.shape Read:=
  fun i j p=>(F z0).Pminus.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectPRead432:LiteralFiniteReads432 WF.P.shape Read:=
  fun i j p=>(F z0).P.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectPcRead432:LiteralFiniteReads432 WF.Pc.shape Read:=
  fun i j p=>(F z0).Pc.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectM0Read432:LiteralFiniteReads432 WF.M0.shape Read:=
  fun i j p=>(F z0).M0.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectMcRead432:LiteralFiniteReads432 WF.Mc.shape Read:=
  fun i j p=>(F z0).Mc.reads (actualFineCenteredSlot step.L cutF i).1
                   (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectEpRead432:LiteralFiniteReads432 WF.Ep.shape Read:=
  fun i j p=>(F z0).Ep.reads (actualCoarseCenteredSlot cutC i).1
                 (actualFineCenteredSlot step.L cutF j).1 p.val

def actualFirstDirectEhRead432:LiteralFiniteReads432 WF.Eh.shape Read:=
  fun i j p=>(F z0).Eh.reads (actualFineCenteredSlot step.L cutF i).1
                 (actualCoarseCenteredSlot cutC j).1 p.val
local notation "rPplus" => actualFirstDirectPplusRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rJ" => actualFirstDirectJRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rPc" => actualFirstDirectPcRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rPminus" => actualFirstDirectPminusRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rP" => actualFirstDirectPRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rM0" => actualFirstDirectM0Read432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rMc" => actualFirstDirectMcRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rEp" => actualFirstDirectEpRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep
local notation "rEh" => actualFirstDirectEhRead432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a wave tree lower keep

def actualFirstDirectOpenRead432:LiteralFiniteReads432
    (actualOpenPath WF.Pplus.shape WF.J.shape WF.Pc.shape WF.Pminus.shape WF.P.shape
      WF.Ep.shape WF.Eh.shape) Read:=
  actualOpenLiteralReads432 rPplus rJ rPc rPminus rP rEp rEh

def actualFirstDirectContinuedPairRead432:LiteralFiniteReads432
    (actualContinuedPairPath WF.Pplus.shape WF.J.shape WF.Pc.shape WF.Pminus.shape WF.P.shape
      WF.M0.shape WF.Mc.shape) Read:=
  actualContinuedPairLiteralReads432 rPplus rJ rPc rPminus rP rM0 rMc


section OriginalAssignmentSupport
variable {V:Type*}[Fintype V][DecidableEq V]
variable {length:ℕ}
local notation "O" => actualOpenPath WF.Pplus.shape WF.J.shape WF.Pc.shape WF.Pminus.shape WF.P.shape
  WF.Ep.shape WF.Eh.shape
local notation "Cpair" => actualContinuedPairPath WF.Pplus.shape WF.J.shape WF.Pc.shape WF.Pminus.shape WF.P.shape
  WF.M0.shape WF.Mc.shape
variable (key:Fin length↪ActualSlots (Slot N))
variable (d:∀i,ActualWickPhysicalChoice key O Cpair i)
variable (origin:Fin length→Finset V)
variable (baseSupport:V→ActualFirstCompleteSupportRecord432 N M (I:=I))
variable (originalRoute:Fin length→ActualFirstCompleteSupportRecord432 N M (I:=I))

/-- Complete actual source-origin support union (not a second
amplitude or a duplicated seed reserve). No arbitrary new
route read callback; both source partner records remain visible. -/
def mergeFirstActualSupport432
    (a b:ActualFirstCompleteSupportRecord432 N M (I:=I)):
    ActualFirstCompleteSupportRecord432 N M (I:=I) where
  reads:=a.reads++b.reads
  guardRaw:=a.guardRaw∪b.guardRaw
  guardCoarse:=a.guardCoarse∪b.guardCoarse
  structural:=a.structural∪b.structural
  explicitZ:=a.explicitZ∪b.explicitZ

def actualFirstDirectAssignmentRouteSupport432(i:Fin length):
    ActualFirstCompleteSupportRecord432 N M (I:=I):=
  let numerical:=actualAssignedLiteralReads432 key O Cpair
    (actualFirstDirectOpenRead432 A step hNM cutF cutC U gf gc CF CC
      fitF fitC aF aC d0 χ forest η K a wave tree lower keep)
    (actualFirstDirectContinuedPairRead432 A step hNM cutF cutC U gf gc CF CC
      fitF fitC aF aC d0 χ forest η K a wave tree lower keep) d i
  let original:=appendFirstPrimitiveRead432 (originalRoute i) numerical
  ((actualWickRouteOrigin key O Cpair d origin i).toList.map baseSupport).foldl
    mergeFirstActualSupport432 original

end OriginalAssignmentSupport

end Step17Source.Occupied.Marked.OlderReferenceFirst
