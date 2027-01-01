import B7ActualOldSelectedPostNumericReadAgreement432
import B7ActualOldSymScalarSelectedNumericCompleteRead432
import ActualOldCumulativeGraphScalarHeldFamily432
import B7ActualOldNativeCoarseSelectedPost432

/-! Literal selected symmetric graph per-path coefficient read.
The graph family uses actual physical path identity derived
from the same countable complete graph read, never an
independently fitted finite row. Both endpoints reindexed once
to native before selecting exterior roles. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read Chart:Type}
variable (B:Chart→ActualOrdinaryCumulativeHeldBundle N M Read)(z0:Chart)
variable (agree:Chart→Read→Prop)
variable (H:∀z,ActualCountablePathReadAgreement432 (B z0).graph (B z).graph (agree z))
variable (cutC:Paper.Lattice M)
variable (keep:∀i j,Finset ((B z0).graph.Path i j))

def actualOldGraphSelectedIdentityFromRead432:
    ActualHeldPhysicalPathIdentity (fun z=>(B z).graph) z0 where
  shape z:=(H z).shape
  lift z i j p:=((H z).sameLift i j p).symm
  reads z i j p:=((H z).sameReads i j p).symm
  weight z i j p:=((H z).sameWeight i j p).symm

local notation "idG"=>actualOldGraphSelectedIdentityFromRead432 B z0 agree H
local notation "D"=>actualOldCumulativeGraphHeldFamily432 B z0 cutC idG keep
local notation "ReadD"=>actualOldCumulativeGraphHeldReads432 B z0 cutC idG keep
variable (hAgree0:∀e,agree z0 e)

/-- Actual finite selected graph coefficient remains the same
on its complete true read. Even if base-to-base path
equivalence is not definitional identity, compare both values
to the same original anchor coefficient. -/
theorem actualOldGraphSelectedNumericalReadEq432(z:Chart)(i j:Slot M)
    (p:D.shape.Path i j)(hp:∀e∈ReadD i j p,agree z e):
    D.coeff z0 i j p=D.coeff z i j p:=by
  let x:=(actualCoarseCenteredSlot cutC i)
  let y:=(actualCoarseCenteredSlot cutC j)
  have h0:=(H z0).coefficient x.1 y.1 p.val (fun e _=>hAgree0 e)
  have hz:=(H z).coefficient x.1 y.1 p.val hp
  exact congrArg (fun m=>m x.2 y.2) (h0.symm.trans hz)

local notation "Dn"=>actualOldNativeCoarseHeldPath432 M cutC D
local notation "ReadDn"=>actualOldNativeCoarseHeldReads432 M cutC D ReadD

theorem actualOldNativeGraphSelectedNumericalReadEq432(z:Chart)
    (i j:XuGap.ActualFiniteSU2OverlapU01.Slot M.val)(p:Dn.shape.Path i j)
    (hp:∀e∈ReadDn i j p,agree z e):
    Dn.coeff z0 i j p=Dn.coeff z i j p:=
  actualOldGraphSelectedNumericalReadEq432 B z0 agree H cutC keep hAgree0 z
    (actualOldNativeAuthorCoarseSlot432 M cutC i)
    (actualOldNativeAuthorCoarseSlot432 M cutC j) p hp

end
end Step17Source.Occupied.Marked
