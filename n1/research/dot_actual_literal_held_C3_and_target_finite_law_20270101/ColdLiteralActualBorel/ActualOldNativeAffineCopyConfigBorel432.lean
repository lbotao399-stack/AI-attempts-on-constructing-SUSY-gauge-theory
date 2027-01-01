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

theorem actualOldNativeReplicaBorel432:
    Measurable (fun V:Config M.val=>centeredReplica (n:=N.val) step.L V):=by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he:crosses step.L e.1 e.2
  · simpa [centeredReplica,he] using (measurable_pi_apply (physicalParent (m:=M.val) step.L e.1,e.2):
      Measurable (fun V:Config M.val=>V (physicalParent step.L e.1,e.2)))
  · simpa [centeredReplica,he] using (measurable_const:Measurable (fun _V:Config M.val=>(1:SU2)))

theorem actualOldNativeAffineSignedConfigBorel432(h:H):
    Measurable (fun U:Config N.val=>actualOldNativeAffineSignedField432 U h):=by
  apply measurable_pi_iff.mpr
  intro e
  by_cases he:h.2 e.2=true
  · simpa [actualOldNativeAffineSignedField432,he] using
      (measurable_pi_apply (actualOldNativeAffineSignedStored432 h e):
        Measurable fun U:Config N.val=>U (actualOldNativeAffineSignedStored432 h e))
  · simp only [actualOldNativeAffineSignedField432,if_neg he]
    exact (measurable_pi_apply (actualOldNativeAffineSignedStored432 h e):
        Measurable fun U:Config N.val=>U (actualOldNativeAffineSignedStored432 h e)).inv

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplicaBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedConfigBorel432
