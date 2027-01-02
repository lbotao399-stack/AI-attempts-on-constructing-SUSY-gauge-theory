import ActualOldNativeCanonicalRatioPotentialGuard432
import ActualOldNativeCanonicalRatioCoverStageRadius432
/-! True actual determining cover radius is large enough for the
same geometry-only original all-depth support guard. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable (N M:ℕ+)(step:ActualOrdinaryHistoryStep)
local instance b1GuardStageN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1GuardStageM:NeZero M.val:=⟨M.ne_zero⟩
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {I:Type}
theorem actualOldNativeCanonicalRatioGuardStageConnected432(cut P:ℕ)(r Ds:ℝ)(hr:0≤r)(loc:I↪Col)(q:RatioLabel Col I)
    (h:let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
      actualOldNativeRatioLabelPotentialGuard432 (actualOldNativeColumnDist432 N M step.L) (2*B+(r/10+2)) (2*B) loc q):
    let b:=actualOldNativeCanonicalRatioCoverBall432 step cut P r Ds
    (ratioFullReads loc q).IsChain (fun p q=>((actualOldNativeRatioReadSiteBall432 N M step.L p b)∩(actualOldNativeRatioReadSiteBall432 N M step.L q b)).Nonempty):=by
  intro b
  let B:=actualOldNativeCanonicalRowSupportRadius432 (step:=step) cut P
  let R:=actualOldNativeCanonicalRatioCoverRadius432 step cut P r Ds
  have hB:0≤B:=by
    unfold B actualOldNativeCanonicalRowSupportRadius432
    exact (show (0:ℝ)≤((cut+4:ℕ):ℝ)/(step.L:ℝ)+3 by positivity).trans (le_max_left _ _)
  have hrow:B≤actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B:=le_max_left _ _
  have hb:R≤(b:ℝ):=Nat.le_ceil _
  change 3*B+2*(r/10+2)+actualOldNativeCanonicalRowFieldValueRadius432 step cut P Ds B≤(b:ℝ) at hb
  exact actualOldNativeRatioPotentialGuardConnected432 (N:=N) (M:=M) (step:=step) b (2*B+(r/10+2)) (2*B) (by linarith) (by linarith) loc q h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRatioGuardStageConnected432
