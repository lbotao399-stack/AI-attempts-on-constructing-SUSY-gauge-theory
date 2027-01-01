import ActualOldNativeSameBorelSelectedDQReentry432
/-! Exact same original Borel h/c bank gives the physically chosen shared
log table as a measurable function of the actual physical U. This
reuses the bank's two Borel selectors; no comparison-gauge selection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
theorem actualOldNativeSameBorelFrameReadMeasurable432:
    Measurable (actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T):=by
  apply measurable_pi_iff.mpr
  intro y
  apply measurable_pi_iff.mpr
  intro p
  let B:=actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T y
  have hc:Measurable (fun U:Config N.val=>B.c (B.h U)):=B.cBorel.comp B.hBorel
  have hh:Measurable (fun U:Config N.val=>B.h U p.1):=(measurable_pi_apply p.1).comp B.hBorel
  have hp:Measurable (fun U:Config N.val=>B.c (B.h U)*B.h U p.1):=hc.mul hh
  exact (measurable_pi_apply p.2).comp (actualOldCompactLogVectorBorel432.comp hp)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelFrameReadMeasurable432
