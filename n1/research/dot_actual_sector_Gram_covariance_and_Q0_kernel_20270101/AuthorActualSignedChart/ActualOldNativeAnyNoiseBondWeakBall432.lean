import ActualOldNativeSharedLiftWeakPathCap432
import ActualOldNativeRawWeakSiteParent432
import ActualOldNativeWeakCutSupport432

/-! Actual arbitrary signed-channel bond e: every true pair/root
and all tagged middle-line reads lie in a small physical parent ball
centered at e's actual coarse endpoint. No row selector callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

theorem actualOldNativeAnyNoiseBondWeakBall432
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (e:Link M.val)
    (P:ℕ)(hLift:∀x k,|T.lift x k|≤(P:ℤ))
    {TagB:Type}(member:Link M.val→TagB→I):
    let B:=5*step.L+12*P
    let w:=actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite e.1) (60*B+20)
    (∀y,(y=e.1∨y=advance e.1 e.2)→∀x z o,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift x)))
      (actualOrderedLiftRoute o (T.lift z-T.lift x)),f∈w)∧
    (∀y,(y=e.1∨y=advance e.1 e.2)→∀x o,∀f∈actualRouteReads
      (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o (T.lift x)),f∈w)∧
    (∀j:TagB,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (T.lift (member e j))))
      (List.replicate step.L (.inl e.2)),f∈w):=by
  dsimp only
  let K:=step.L+8*P
  let q:=toNativeSite e.1
  let R:=60*(5*step.L+12*P)+20
  have hnear:∀y,(y=e.1∨y=advance e.1 e.2)→nativeSupDist q (toNativeSite y)≤1:=by
    intro y hy
    rcases hy with rfl|rfl
    · simpa only [q,endSigned,List.length_nil] using (actualOldNativeWeakEndpointRadius432 e.1 ([]:List Step)).trans (by decide : (0:ℕ)≤1)
    · simpa [q,endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 e.1 [.inl e.2]
  have hcap:=actualOldNativeSharedLiftWeakPathCap432 T P hLift
  have hcan:∀x,(canonicalRoute (T.lift x)).length≤K:=by
    intro x
    rw [←actualOldOrderedLiftRouteLenEq432 (Equiv.refl _) _]
    exact hcap.2.2 x _
  have hstart:∀y,(y=e.1∨y=advance e.1 e.2)→∀x:I,
      nativeSupDist q (nativeCenteredParent (m:=M.val) step.L
        (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift x))))≤K/step.L+2:=by
    intro y hy x
    have h1:=hnear y hy
    have h2:=actualOldNativeRawSiteParentRadius432 step hNM y (T.lift x) K (hcan x)
    exact (actualOldNativeWeakSupTriangle432 q (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift x))))).trans (by omega)
  have hroot:∀y,(y=e.1∨y=advance e.1 e.2)→
      nativeSupDist q (nativeCenteredParent (m:=M.val) step.L (fineCenter step.L step.hL hNM y))≤K/step.L+2:=by
    intro y hy
    rw [actualOldNativeFineCenterParentRead432]
    exact (hnear y hy).trans (Nat.le_trans (by decide : (1:ℕ)≤2) (Nat.le_add_left 2 (K/step.L)))
  have hrad:K/step.L+2+K/step.L+1≤R:=by
    have hdiv:=Nat.div_le_self K step.L
    dsimp [K,R] at *
    omega
  refine ⟨?_,?_,?_⟩
  · intro y hy x z o f hf
    exact actualOldNativeWeakFinePathInside432 step hNM q R (K/step.L+2) K _ _
      (hstart y hy x) (hcap.2.1 x z o) hrad f hf
  · intro y hy x o f hf
    exact actualOldNativeWeakFinePathInside432 step hNM q R (K/step.L+2) K _ _
      (hroot y hy) (hcap.2.2 x o) hrad f hf
  · intro j f hf
    exact actualOldNativeWeakFinePathInside432 step hNM q R (K/step.L+2) K _ _
      (hstart e.1 (Or.inl rfl) (member e j)) (by simpa only [List.length_replicate] using (show step.L≤K from hcap.1)) hrad f hf
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnyNoiseBondWeakBall432
