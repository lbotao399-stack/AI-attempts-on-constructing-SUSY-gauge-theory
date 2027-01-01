import ActualOldNativeRawLocalTreeGauge432
import ActualOldLocalGaugeStoredTransportCore432
/-! The actual original local tree reduction is idempotent. Its
tree gauge depends only on true physical stored tree reads, which are
all 1 after reduction. This permits the original compact profiles
to be evaluated after reduction, without assuming raw angles are
gauge invariant. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
noncomputable section
variable {N M:ℕ+}
local instance b1TreeIdemNW9449:NeZero N.val:=⟨N.ne_zero⟩
local instance b1TreeIdemMW9449:NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
  (tag:Site M.val→FrameOrder)
local notation "G" => (fun U:Config N.val=>actualOldNativeRawLocalTreeGauge432 step hn tag U)
local notation "reduce"=> (fun U:Config N.val=>actualOldLocalGaugeField432 (G U) U)
local notation "Mask"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag
theorem actualOldNativeSignedTransportOneField432(x:Site N.val)(p:List Step):
    signedTransport (fun _:Link N.val=>(1:SU2)) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>cases s <;> simp [signedTransport,stepUnit,ih]
theorem actualOldNativeRawLocalTreeGaugeOfTreeOne432(U:Config N.val)
    (h:∀e,Mask e=true→U e=1):G U=fun _=>1:=by
  change actualOldNativeRawLocalTreeGauge432 step hn tag U=fun _=>1
  rw [actualOldNativeRawLocalTreeGaugeDepends432 step hn tag U (fun _=>1) h]
  funext x
  unfold actualOldNativeRawLocalTreeGauge432
  exact actualOldNativeSignedTransportOneField432 _ _
theorem actualOldNativeRawLocalTreeReducedTreeOne432(U:Config N.val)(e:Link N.val)
    (he:Mask e=true):reduce U e=1:=
  actualOldNativeRawLocalTreeGaugeMaskOne432 step hn tag U e he
theorem actualOldNativeRawLocalTreeReduceIdempotent432(U:Config N.val):
    reduce (reduce U)=reduce U:=by
  have h:=actualOldNativeRawLocalTreeGaugeOfTreeOne432 step hn tag (reduce U)
    (actualOldNativeRawLocalTreeReducedTreeOne432 step hn tag U)
  change actualOldNativeRawLocalTreeGauge432 step hn tag (reduce U)=fun _=>1 at h
  change actualOldLocalGaugeField432 (actualOldNativeRawLocalTreeGauge432 step hn tag (reduce U)) (reduce U)=reduce U
  rw [h]
  funext e
  simp [actualOldLocalGaugeField432]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeGaugeOfTreeOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawLocalTreeReduceIdempotent432
