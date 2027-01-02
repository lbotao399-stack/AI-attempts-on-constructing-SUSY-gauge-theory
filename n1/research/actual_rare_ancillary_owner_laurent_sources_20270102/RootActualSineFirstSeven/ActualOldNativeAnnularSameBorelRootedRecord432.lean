import ActualOldNativeSameBorelSelectedDQReentry432
import ActualProtectedRecordRootedLinearCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}[NeZero N.val][NeZero M.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
-- Same selected historical Borel record changes only the two compact logs.
-- Its literal rooted flat linear response keeps the actual geometry, order,
-- weights and member roster. This is not a flat substitution for DQ.
theorem actualOldNativeAnnularSameBorelRootedRecord432
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (U:Config N.val)(e:Link M.val)(A:Cochain N.val):
    actualFirstRecordRootedBondLinear432
      (actualFirstSharedSiteBondRecord432 N M step.L step.J
        (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e) A=
    actualFirstRecordRootedBondLinear432
      (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e) A:=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSameBorelRootedRecord432
