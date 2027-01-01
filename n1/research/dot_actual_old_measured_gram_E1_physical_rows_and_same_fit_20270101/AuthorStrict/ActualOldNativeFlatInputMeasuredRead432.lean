import ActualOldNativeActualMeasuredDQMatrixAction432
import ActualOldNativeFlatSharedSiteCore432
import ActualOldNativeScheduledRegisteredMismatchCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- The literal local proof comparator used in the old mismatch receiver
has precisely the true original measured DQ on the same shared
geometry's identity zero-log record, rather than a newly chosen
gradient. Original nonflat record z is irrelevant to its rooted linear
formula. -/
theorem actualOldNativeFlatInputMeasuredRead432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hNM:N.val=step.L*M.val)(T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ)(q:BC (RegisteredBond M.val)):
    actualOldNativeFlatLinearInput432 steps step row hNM T A B0 (.inr q)=
      Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        ∑a:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1)
          (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeFlatSharedSite432 T) step.hL hNM q.1)
          q.2 a*A a.1.1 (a.1.2,a.2)):=by
  let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeFlatSharedSite432 T) step.hL hNM q.1
  have hz:=actualOldNativeFlatSharedRecordZero432 T step.hL hNM q.1
  rw [actualOldNativeActualMeasuredDQMatrixAction432 step.hL D hz.1 hz.2
    (fun a=>A a.1.1 (a.1.2,a.2)) q.2]
  rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFlatInputMeasuredRead432
