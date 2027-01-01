import ActualOldNativeFlatDQColorScalar432
import ActualOldNativeRootedLinearGlobalBound432
import ActualOldNativeSharedLiftWeakPathCap432
/-! Exact same-tag flat actual copied Q derivative price, independent
of Gflat numerical fit. The original T.lift and all order paths
survive the genuine identity-field Borel refit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
theorem actualOldNativeSameTagFlatDirectDQBound432
    (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (h:ActualOldNativeAffineChannel432)(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N):
    |actualOldDirectReferenceDQValue432 N
      (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L (1:Config M.val)) h)
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T (1:Config M.val) h e) c q|≤
      5*(step.L+8*(P:ℝ)):=by
  let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T (1:Config M.val) h e
  obtain ⟨hzL,hzR⟩:=actualOldNativeFlatAffineChosenBondZero432 (hNM:=hNM) T h e
  rw [actualOldNativeFlatSignedCopiedField432 (N:=N) (M:=M) (step:=step) h]
  rcases q with ⟨q,d⟩
  rw [actualOldNativeFlatDirectDQColorScalar432 step.hL D hzL hzR q c d]
  have hPath:=actualOldNativeSharedLiftWeakPathCap432 (T h) P (hLift h)
  have hD:=actualOldNativeRootedRecordGlobalBound432 step.hL D (fun e=>if e=q then 1 else 0)
    1 (by norm_num) (fun e=>by split <;> norm_num) (step.L+8*P) hPath.1
    (fun i j o=>hPath.2.1 i j o) (fun i j o=>hPath.2.1 i j o)
  simp only [mul_one] at hD
  by_cases hc:c=d
  · simpa [hc,Nat.cast_add,Nat.cast_mul] using hD
  · simp [hc] <;> positivity
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameTagFlatDirectDQBound432
