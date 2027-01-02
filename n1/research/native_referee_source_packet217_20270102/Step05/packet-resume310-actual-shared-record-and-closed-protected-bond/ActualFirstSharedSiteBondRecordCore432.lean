import ActualOldSharedProtectedSiteGeometryCoreUnified432
import ActualProtectedRecordGeometryCore432
import ActualOldNativeFineCenterStraight432

/-! Literal original shared-site per-bond constructor from
ActualOldSharedProtectedSiteGeometryCore432, split after its already
recovered table type. Only imports and the exact same fineCenterStraight
theorem name are rebound to the strict current donors. Do not coimport
the unsplit historical declaration. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)

def actualFirstSharedSiteBondRecord432 (b:Link M.val):
    ActualFirstProtectedBondRecord432 N (I:=I) L J where
  rootL:=fineCenter L hL hNM b.1
  rootR:=fineCenter L hL hNM (advance b.1 b.2)
  axis:=b.2
  lift:=T.lift
  σL:=T.order b.1
  σR:=T.order (advance b.1 b.2)
  r0:=T.r0
  member:=T.member
  zL:=T.z b.1
  zR:=T.z (advance b.1 b.2)
  rootLift:=T.rootLift
  memberLift:=T.memberLift
  rootSpacing:=by
    exact actualOldNativeFineCenterStraight432 L hL hNM b.1 b.2

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSharedSiteBondRecord432
