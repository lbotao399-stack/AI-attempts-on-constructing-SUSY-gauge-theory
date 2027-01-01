import ActualOldNativeAllChannelSupportRadius432
import ActualOldNativeSignedFineCenter432
import ActualOldNativeSharedLiftStageRadius432
import ActualOldNativeLiteralCenteredT0432

/-! Exact native all-channel protected DQ physical support radius from
the actual chosen copied Borel table. The actual signed fine center
is the same signed coarse root. True complete mid-read support and the
shared lift enclosure supply the uniform radius before the physical
period; the literal complete T0 has enclosure (J+3)L. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)

theorem actualOldNativeAllChannelDQCanonicalRadius432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (h:H)(b:Link M.val)(c:Fin 3)(q:ActualOldOrdinaryNativeCol432 N)
    (hr:let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h b
      actualOldNativeAffineSignedStoredInv432 h q.1 ∈
        actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis):
    dist (actualOldNativeAllChannelRowAnchor432 N M step.L (h,.inr (b,c)))
      (actualOldNativePhysicalColumnAnchor432 N M step.L q)≤
        ((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2:=by
  let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h b
  have hroot:nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h D.rootL)=
      toNativeSite (actualOldNativeAffineSignedSite432 h b.1):=
    actualOldNativeSignedFineCenterParent432 step.L step.hL hNM h b.1
  have hcap:step.L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D≤5*step.L+12*P:=by
    exact actualOldNativeSharedRecordReadStageRadius432 N M step.L step.J
      (actualOldNativeAffineChosenTable432 (hNM:=hNM) T V h) P (hLift h) step.hL hNM b
  exact actualOldNativeAllChannelDQSupportRadiusFromSignedRoot432 step.L step.hL hNM h b c q D hroot
    (5*step.L+12*P) hcap hr

theorem actualOldNativeLiteralT0LiftStageBounds432
    (T0:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=ActualOldNativeT0Label432 step.L step.J))
    (hLift:∀h,(T0 h).lift=actualOldNativeT0Lift432 step.L step.J):
    ∀h i k,|(T0 h).lift i k|≤(actualOldNativeT0Radius432 step.L step.J:ℤ):=by
  intro h i k
  rw [hLift h]
  exact actualOldNativeT0LiftBounds432 step.L step.J i k
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelDQCanonicalRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0LiftStageBounds432
