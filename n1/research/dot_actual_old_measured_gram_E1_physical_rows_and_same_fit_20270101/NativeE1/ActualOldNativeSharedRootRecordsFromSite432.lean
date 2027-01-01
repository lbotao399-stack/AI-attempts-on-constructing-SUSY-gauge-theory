import ActualOldNativeSharedRootGradientFamily432
import ActualOldSharedProtectedSiteGeometryCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Literal original shared site-table producer; all per-record
geometry equations are definitional. No arbitrary per-bond record
family or equality of separately fitted endpoints. -/
def actualOldNativeSharedRootRecordsFromSite432
    (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))(hL:0<L)
    (hNM:N.val=L*M.val):
    ActualOldSharedRootRecords432 (I:=I) (J:=J) hL hNM where
  D y i:=actualFirstSharedSiteBondRecord432 N M L J T hL hNM (y,i)
  lift:=T.lift
  r0:=T.r0
  member:=T.member
  left:=fun _ _=>rfl
  right:=fun _ _=>rfl
  axis:=fun _ _=>rfl
  sameLift:=fun _ _=>rfl
  sameRoot:=fun _ _=>rfl
  sameMember:=fun _ _=>rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRootRecordsFromSite432
