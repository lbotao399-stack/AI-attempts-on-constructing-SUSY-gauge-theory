import B7ActualFirstVariableCorrectedHeldWick432
import ActualFirstHeldCompletePrimitiveFamilies432
/-! Exact same fixed finite primitive path roster and author slots,
on actual first corrected variable m selected used law. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
variable {N M:ℕ+}{Read:Type}
variable {FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(readF readColumn readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)

local notation "F" => firstWickVariableCorrected A L m hL cutF cutC U gf gc CF CC fitF fitC
  aF aC d0 χ forest η K a readF readColumn readVs readC wave
local notation "z0" => (0:A.used→ℝ)

/-- The original author input/output slot order is retained by the
physical centered coordinate lookup. Every held primitive is from
F(z), not an independently supplied kernel after the Z draw. -/
def actualFirstVariableCorrectedHeldCompletePrimitives (keep:ActualWickPrimitiveKeep (F z0)):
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

end Step17Source.Occupied.Marked.CorrectedVariableFirst
