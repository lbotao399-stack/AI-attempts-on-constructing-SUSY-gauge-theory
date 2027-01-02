import ActualOldSharedProtectedSiteGeometryCoreUnified432

/-! Across two physical periods the actual registered common offset
table has the same chosen sample member whenever the literal
integer-offset roster is identical and injective. This uses existing
actual memberLift receipts, not an assumed branch equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
variable {N M N' M':ℕ+}{L J:ℕ}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem rawTopNativeCrossPeriodTableMember432
    (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (T':ActualFirstSharedProtectedSiteTable432 N' M' L J (I:=I))
    (hLift:T.lift=T'.lift)(hInj:Function.Injective T.lift):
    T.member=T'.member:=by
  funext d
  apply hInj
  rw [T.memberLift d, hLift, T'.memberLift d]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodTableMember432
