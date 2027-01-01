import ActualOldOrdinaryCumulativeScalarReentry432
import ActualOldSelectedGraphScalarBasisPrice432
import ActualFirstHeldAuthorPrimitiveBindings432

/-! Bind the actual cumulative same-X graph and the actual OLD
scalar bank into the fixed common physical label families used
by the selected component. The numerical chart is the genuine
held one. No changed graph/trace label selected per chart. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}{Read Chart:Type}
variable (B:Chart→ActualOrdinaryCumulativeHeldBundle N M Read)(z0:Chart)

def actualOldCumulativeGraphHeldFamily432
    (cutC:Paper.Lattice M)
    (id:ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) z0)
    (keep:∀i j,Finset ((B z0).graph.Path i j)):
    ActualHeldPathFamily Chart (Slot M) (Slot M):=
  actualPhysicalHeldFamily (fun z=>(B z).graph) z0 id
    (actualCoarseCenteredSlot cutC) (actualCoarseCenteredSlot cutC) keep

def actualOldCumulativeGraphHeldReads432
    (cutC:Paper.Lattice M)
    (id:ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) z0)
    (keep:∀i j,Finset ((B z0).graph.Path i j))
    (i j:Slot M)
    (p:(actualOldCumulativeGraphHeldFamily432 B z0 cutC id keep).shape.Path i j):
    List Read:=
  (B z0).graph.reads _ _ p.val

theorem actualOldCumulativeGraphHeldReads_exact432
    (cutC:Paper.Lattice M)
    (id:ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) z0)
    (keep:∀i j,Finset ((B z0).graph.Path i j))
    (z:Chart)(i j:Slot M)
    (p:(actualOldCumulativeGraphHeldFamily432 B z0 cutC id keep).shape.Path i j):
    (B z).graph.reads (actualCoarseCenteredSlot cutC i).1
      (actualCoarseCenteredSlot cutC j).1 (id.shape z _ _ p.val)=
      actualOldCumulativeGraphHeldReads432 B z0 cutC id keep i j p:=
  id.reads z _ _ p.val

section Scalar
variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (gaugeIn gaugeOut:List ActualOrdinaryHistoryStep)(σin σout:ℝ)
variable (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
variable (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
variable (a lo hi:ℝ)
variable (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
variable (keepLog:∀z,Finset (ActualOrdinaryCompressionLogKey (B z)))
variable (Scl:Chart→PathMatrix (Slot M) (Slot M))
local notation "Iread" z => actualOldOrdinaryIncomingScalarOnX432 s (B z) cutF cutC
    gaugeIn σin incIn Rin a keepRi keepJi

def actualOldCumulativeScalarSelectedBank432(z:Chart):
    PathMatrix (Slot M) (Slot M):=
  actualOldOrdinaryCumulativeScalarComplete432 s (B z) cutC gaugeOut σout incOut Rout
    a lo hi keepRo keepJo (keepLog z) (Iread z) (Scl z)

def actualOldCumulativeScalarSelectedReads432
    (rX:∀z,ActualStationaryLink N→List Read)
    (rUs:∀z,ActualStationaryLink M→List Read)
    (rCl:∀z i j,(Scl z).Path i j→List Read)
    (z:Chart)(i j:Slot M)
    (p:(actualOldCumulativeScalarSelectedBank432 B s cutF cutC gaugeIn gaugeOut σin σout
      incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo keepLog Scl z).Path i j):
    List Read:=
  actualOldOrdinaryCumulativeScalarReads432 s (B z) cutC gaugeOut σout incOut Rout
    a lo hi keepRo keepJo (keepLog z) (Iread z) (Scl z)
    (rUs z)
    (actualOldOrdinaryIncomingScalarReads432 s (B z) cutF cutC gaugeIn σin incIn Rin
      a keepRi keepJi (rX z)) (rCl z) i j p

local notation "P" z => actualOldCumulativeScalarSelectedBank432 B s cutF cutC gaugeIn gaugeOut
    σin σout incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo keepLog Scl z

/-- True finite scalar label identity is an explicit source
receipt, including contour and Scl structural selections.
Its weights and complete read lists cannot silently change. -/
structure ActualOldScalarHeldLabelIdentity432
    (rX:∀z,ActualStationaryLink N→List Read)
    (rUs:∀z,ActualStationaryLink M→List Read)
    (rCl:∀z i j,(Scl z).Path i j→List Read) where
  shape:∀z i j,(P z0).Path i j≃(P z).Path i j
  weight:∀z i j p,(P z).weight i j (shape z i j p)=(P z0).weight i j p
  reads:∀z i j p,
    actualOldCumulativeScalarSelectedReads432 B s cutF cutC gaugeIn gaugeOut σin σout
      incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl
      z i j (shape z i j p)=
    actualOldCumulativeScalarSelectedReads432 B s cutF cutC gaugeIn gaugeOut σin σout
      incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl
      z0 i j p

def actualOldCumulativeScalarHeldFamily432
    (rX:∀z,ActualStationaryLink N→List Read)
    (rUs:∀z,ActualStationaryLink M→List Read)
    (rCl:∀z i j,(Scl z).Path i j→List Read)
    (id:ActualOldScalarHeldLabelIdentity432 B z0 s cutF cutC gaugeIn gaugeOut σin σout
      incIn Rin incOut Rout a lo hi keepRi keepJi keepRo keepJo keepLog Scl rX rUs rCl):
    ActualHeldPathFamily Chart (Slot M) (Slot M) where
  shape:=P z0
  coeff z i j p:=(P z).coef i j (id.shape z i j p)

end Scalar
end
end Step17Source.Occupied.Marked
