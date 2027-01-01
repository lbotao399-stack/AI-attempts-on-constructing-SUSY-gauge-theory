import ActualOldNativeAffineCopyConfigBorel432
import ActualOldNativeAllChannelLiteralT0432
/-! The selected original actual h/c compact Borel bank yields one
Borel family of true physical frame coordinates from the SAME held V
for all signed-coordinate channels. No new sample or independent gauge. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
set_option maxHeartbeats 400000
local notation "H"=>ActualOldNativeAffineChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I"=>ActualOldNativeT0Label432 step.L step.J

theorem actualOldNativeAllChannelLiteralT0Borel432(order:Site M.val→FrameOrder):
    Measurable (fun V:Config M.val=>fun (h:H) (y:Site M.val)=>
      (actualOldNativeAffineChosenTable432 (step:=step) (hNM:=hNM)
        (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order) V h).z y):=by
  apply measurable_pi_iff.mpr
  intro h
  apply measurable_pi_iff.mpr
  intro y
  apply measurable_pi_iff.mpr
  intro p
  let T:=actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order h
  let B:=actualOldNativeSameBorelFrameBank432 (step:=step) (hNM:=hNM) T y
  have hU:Measurable (fun V:Config M.val=>actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h):=
    (actualOldNativeAffineSignedConfigBorel432 (N:=N) h).comp (actualOldNativeReplicaBorel432 (N:=N) (M:=M) (step:=step))
  have hh:Measurable (fun V:Config M.val=>B.h (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h)):=B.hBorel.comp hU
  have hc:=B.cBorel.comp hh
  have hx:Measurable (fun V:Config M.val=>B.h (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h) p.1):=
    (measurable_pi_apply p.1).comp hh
  exact (measurable_pi_apply p.2).comp (actualOldCompactLogVectorBorel432.comp (hc.mul hx))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplicaBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedConfigBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelLiteralT0Borel432
