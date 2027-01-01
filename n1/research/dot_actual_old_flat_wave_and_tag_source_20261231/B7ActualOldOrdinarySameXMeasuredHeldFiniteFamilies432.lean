import B7ActualOldOrdinarySameXMeasuredTemplateHeld432
import ActualFirstHeldCompletePrimitiveFamilies432
/-! Literal OLD Wilson-start ordinary same-X measured template selected finite
primitive and graph families. All fixed actual keys retained as
in original held first family; incoming and outgoing measured
stationary degree keys are genuine frozen T data. The four-field
shape identities follow from fixed actual measured canonical
incidence (see B7 stationary graph fixed held identity note).
Proof scripts not replayed; no numeric cap inferred. -/
noncomputable section
namespace Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open Matrix
open scoped BigOperators Matrix

variable {N M:ℕ+}{Read Key J I R FineCell CoarseCell:Type}
  [Fintype J][Nonempty J][DecidableEq J]
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)


variable (hcut:A.cut=T.common.cutF)
variable (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=N.val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)
variable (readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (incOut:ActualStationaryAxisIncidence M)(wave:ℂ)

local notation "B" => actualMeasuredOldOrdinarySameXAll A T hcut U gf gc CF CC fitF fitC
    aF aC d0 χ readVs incOut wave
local notation "z0" => (0:A.used→ℝ)
/-- Literal author input/output slot order; each path from the same actual B z. -/
def actualMeasuredOldOrdinaryHeldCompletePrimitives
    (keep:ActualWickPrimitiveKeep (B z0).wick):
    ActualHeldWickPrimitiveFamilies (A.used→ℝ) N M where
  Pplus:=actualPhysicalHeldFamily (fun z=>(B z).wick.Pplus) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.Pplus
  J:=actualPhysicalHeldFamily (fun z=>(B z).wick.J) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.J
  Pminus:=actualPhysicalHeldFamily (fun z=>(B z).wick.Pminus) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.Pminus
  P:=actualPhysicalHeldFamily (fun z=>(B z).wick.P) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.P
  Pc:=actualPhysicalHeldFamily (fun z=>(B z).wick.Pc) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.Pc
  M0:=actualPhysicalHeldFamily (fun z=>(B z).wick.M0) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.M0
  Mc:=actualPhysicalHeldFamily (fun z=>(B z).wick.Mc) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.Mc
  Ep:=actualPhysicalHeldFamily (fun z=>(B z).wick.Ep) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualCoarseCenteredSlot T.common.cutC) (actualFineCenteredSlot T.common.spinStep.L A.cut) keep.Ep
  Eh:=actualPhysicalHeldFamily (fun z=>(B z).wick.Eh) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualFineCenteredSlot T.common.spinStep.L A.cut) (actualCoarseCenteredSlot T.common.cutC) keep.Eh



def actualMeasuredOldOrdinaryHeldGraphFamily
    (keep:∀i j,Finset ((B z0).graph.Path i j)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  actualPhysicalHeldFamily (fun z=>(B z).graph) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualCoarseCenteredSlot T.common.cutC) (actualCoarseCenteredSlot T.common.cutC) keep

/-- The true same actual scalar family, including the routed prior
Iin, full measured Rout2/R/J, actual relative contour and supplied
raw full nonlinear Scl of the SAME used chart. The contour keys
and other finite keeps are fixed at z0. This uses their exact
structural path identity, not only equality of cardinality. -/
def actualMeasuredOldOrdinaryHeldScalarFamily
    (σin σout:ℝ)(incIn:ActualStationaryAxisIncidence N)
    (Rin:ActualStationaryScalarTensor N)(lo hi:ℝ)
    (keepRin:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJin:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRout:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJout:Finset (ActualFirstStationaryUnitRootKey M))
    (keepLog:Finset (ActualOrdinaryCompressionLogKey (B z0)))
    (Scl:ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) where
  shape:=actualMeasuredOldOrdinarySameXScalar T (B z0) σin σout incIn Rin incOut lo hi
    keepRin keepJin keepRout keepJout keepLog (Scl.at z0)
  coeff z i j p:=(actualMeasuredOldOrdinarySameXScalar T (B z) σin σout incIn Rin incOut lo hi
    keepRin keepJin keepRout keepJout keepLog (Scl.at z)).coef i j p

end Step17Source.Occupied.Marked.MeasuredOldOrdinaryFinite
