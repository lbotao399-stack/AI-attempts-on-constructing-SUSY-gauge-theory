import ActualFirstHeldSameXDistinctP1432
import ActualFirstVariableSameXBank432
import ActualFirstHeldCompletePrimitiveFamilies432
import ActualChronologicalProjectedSupport432

/-! Corrected variable-m actual first held physical primitive bank.
The earlier held complete primitive binder uses the old firstWick
constructor. This is the corresponding same-chart binder for
repairedSameX and actualFirstVariableSharpWickDistinctP1, including
fixed centered slot/read coordinate maps and same physical law.
Source draft; no quantitative physical callback or convergence claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
variable {N M:ℕ+}{Read FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

namespace ActualFirstHeldPhysicalCoordinates
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(readVs readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)

def firstVariableWickSameXDistinctP1432 (z:A.used→ℝ):
    ActualPhysicalWickPrimitiveBank N M Read:=
  let pair:=A.repairedSameX L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
  actualFirstVariableSharpWickDistinctP1 L m hL
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.Vf))
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.Vstar))
    (actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC pair.Ustar))
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M cutC) η K a
    (readX ∘ actualCenteredFineRead N L cutF)
    (readVs ∘ actualCenteredFineRead N L cutF)
    (readC ∘ actualCenteredCoarseRead M cutC) wave

local notation "F" => A.firstVariableWickSameXDistinctP1432 L m hL cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a readVs readX readC wave
local notation "z0" => (0:A.used→ℝ)

/-- Use original physical author slot embeddings, exact fixed keep
subtypes and common structural labels; no separate fit by z. -/
def firstVariableHeldCompletePrimitives432 (keep:ActualWickPrimitiveKeep (F z0)):
    ActualHeldWickPrimitiveFamilies (A.used→ℝ) N M where
  Pplus:=actualPhysicalHeldFamily (fun z=>(F z).Pplus) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.Pplus
  J:=actualPhysicalHeldFamily (fun z=>(F z).J) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.J
  Pminus:=actualPhysicalHeldFamily (fun z=>(F z).Pminus) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.Pminus
  P:=actualPhysicalHeldFamily (fun z=>(F z).P) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.P
  Pc:=actualPhysicalHeldFamily (fun z=>(F z).Pc) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.Pc
  M0:=actualPhysicalHeldFamily (fun z=>(F z).M0) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.M0
  Mc:=actualPhysicalHeldFamily (fun z=>(F z).Mc) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualFineCenteredSlot L cutF) keep.Mc
  Ep:=actualPhysicalHeldFamily (fun z=>(F z).Ep) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualCoarseCenteredSlot cutC) (actualFineCenteredSlot L cutF) keep.Ep
  Eh:=actualPhysicalHeldFamily (fun z=>(F z).Eh) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot L cutF) (actualCoarseCenteredSlot cutC) keep.Eh

/-- Literal original particle/hole read lists survive the finite
author-slot keep label, on all held evaluations. No read map recovery
from the numerical matrix entries. -/
def firstVariableHeldEpRead432 (keep:ActualWickPrimitiveKeep (F z0))
    (i:Slot M)(j:Slot N)
    (p:keep.Ep (actualCoarseCenteredSlot cutC i).1 (actualFineCenteredSlot L cutF j).1):
    List Read:=
  (F z0).Ep.reads _ _ p.val

def firstVariableHeldEhRead432 (keep:ActualWickPrimitiveKeep (F z0))
    (i:Slot N)(j:Slot M)
    (p:keep.Eh (actualFineCenteredSlot L cutF i).1 (actualCoarseCenteredSlot cutC j).1):
    List Read:=
  (F z0).Eh.reads _ _ p.val

theorem firstVariableHeldEpRead_fixed432 (keep:ActualWickPrimitiveKeep (F z0))
    (i:Slot M)(j:Slot N)
    (p:keep.Ep (actualCoarseCenteredSlot cutC i).1 (actualFineCenteredSlot L cutF j).1)
    (z:A.used→ℝ):
    (F z).Ep.reads (actualCoarseCenteredSlot cutC i).1 (actualFineCenteredSlot L cutF j).1 p.val =
      (F z0).Ep.reads _ _ p.val:=rfl

theorem firstVariableHeldEhRead_fixed432 (keep:ActualWickPrimitiveKeep (F z0))
    (i:Slot N)(j:Slot M)
    (p:keep.Eh (actualFineCenteredSlot L cutF i).1 (actualCoarseCenteredSlot cutC j).1)
    (z:A.used→ℝ):
    (F z).Eh.reads (actualFineCenteredSlot L cutF i).1 (actualCoarseCenteredSlot cutC j).1 p.val =
      (F z0).Eh.reads _ _ p.val:=rfl

end ActualFirstHeldPhysicalCoordinates
end Step17Source.Occupied.Marked
