import ActualOccupiedPhysicalGraphAndLogBanks432

/-! Exact finite subroster of the actual FIRST physical countable
primitive W source, on one fixed held argument chart. The path
identity is proved by the literal constructors (same path shape,
lift, declared reads and weights), not a supplied unrelated
numerical W function. Native source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
variable {N M:ℕ+}{Read:Type}

structure ActualWickPrimitiveKeep (A:ActualPhysicalWickPrimitiveBank N M Read) where
  Pplus:∀i j,Finset (A.Pplus.Path i j)
  J:∀i j,Finset (A.J.Path i j)
  Pminus:∀i j,Finset (A.Pminus.Path i j)
  P:∀i j,Finset (A.P.Path i j)
  Pc:∀i j,Finset (A.Pc.Path i j)
  M0:∀i j,Finset (A.M0.Path i j)
  Mc:∀i j,Finset (A.Mc.Path i j)
  Ep:∀i j,Finset (A.Ep.Path i j)
  Eh:∀i j,Finset (A.Eh.Path i j)

structure ActualHeldWickPrimitiveFamilies (Z:Type)(N M:ℕ+) where
  Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N)
  Ep:ActualHeldPathFamily Z (Slot M) (Slot N)
  Eh:ActualHeldPathFamily Z (Slot N) (Slot M)

variable {FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (L:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)

local notation "F" => A.firstWick L hL cutF cutC U gf gc CF CC fitF fitC
  aF aC d0 χ forest η K a readF readColumn readC wave
local notation "z0" => (0:A.used→ℝ)

/-- The original author input/output slot order is retained by the
physical centered coordinate lookup. Every held primitive is from
F(z), not an independently supplied kernel after the Z draw. -/
def actualFirstHeldCompletePrimitives (keep:ActualWickPrimitiveKeep (F z0)):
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

end Step17Source.Occupied.Marked
