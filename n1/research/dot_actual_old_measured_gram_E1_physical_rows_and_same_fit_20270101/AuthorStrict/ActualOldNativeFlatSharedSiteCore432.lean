import ActualOldSharedProtectedSiteGeometryCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Same actual original site roster and chosen preliminary order;
flat comparator is the zero log at identity, not a new fit. -/
def actualOldNativeFlatSharedSite432(T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I)):
    ActualFirstSharedProtectedSiteTable432 N M L J (I:=I):=
  { T with z:=fun _=>0 }
theorem actualOldNativeFlatSharedRecordZero432
    (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (hL:0<L)(hNM:N.val=L*M.val)(b:Link M.val):
    let R:=actualFirstSharedSiteBondRecord432 N M L J (actualOldNativeFlatSharedSite432 T) hL hNM b
    R.zL=0∧R.zR=0:=⟨rfl,rfl⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatSharedRecordZero432
