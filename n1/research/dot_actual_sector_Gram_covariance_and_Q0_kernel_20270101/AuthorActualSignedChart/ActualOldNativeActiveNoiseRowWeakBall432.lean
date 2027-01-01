import ActualOldNativeAllColorPatchRebound432
import ActualOldNativeSharedLiftWeakPathCap432
import ActualOldNativeRawWeakSiteParent432
import ActualOldNativeWeakCutSupport432
import ActualOldNativeParentPathLipschitzRebound432

/-! Exact active-column local noise row, NOT mismatched M support.
Only crossing physical links have the sole coarse noise bond row.
All actual pair/root and every tagged middle line in the original
chosen table stay in one physical parent ball centered at that active
link. No decoder surjectivity, no additional local path callback. -/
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
variable {H:Type}[DecidableEq H]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance : DecidableEq (ActualOldIdentityInputRow432 N M H):=Classical.decEq _

theorem actualOldNativeAllColorNoiseRowBond432
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (h0:H)(i:Col)(e:Link M.val)(c:Fin 3)
    (he:(h0,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D h0 i.1):
    crosses step.L i.1.1 i.1.2∧e=actualOldLocalPhysicalCoarseBond432 (M:=M) step.L i.1:=by
  obtain ⟨d,_,hd⟩:=Finset.mem_biUnion.mp he
  unfold actualOldNativeSelectedPhysicalRowPatch432 at hd
  split at hd
  · rename_i hcross
    refine ⟨hcross,?_⟩
    rcases Finset.mem_insert.mp hd with hh|hh
    · exact congrArg (fun r:ActualOldIdentityInputRow432 N M H=>match r.2 with
        | .inl _=>e
        | .inr (b,_)=>b) hh
    · obtain ⟨f,_,hf⟩:=Finset.mem_map.mp hh
      have hbad:=congrArg (fun a:ActualOldIdentityInputRow432 N M H=>a.2) hf
      change (Sum.inl (f,0,d):InputRow (RegisteredFace N.val) (Link M.val))=Sum.inr (e,c) at hbad
      cases hbad
  · obtain ⟨f,_,hf⟩:=Finset.mem_map.mp hd
    have hbad:=congrArg (fun a:ActualOldIdentityInputRow432 N M H=>a.2) hf
    change (Sum.inl (f,0,d):InputRow (RegisteredFace N.val) (Link M.val))=Sum.inr (e,c) at hbad
    cases hbad

theorem actualOldNativeActiveNoiseRowWeakBall432
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (D:Link M.val→ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (h0:H)(i:Col)(e:Link M.val)(c:Fin 3)
    (he:(h0,.inr (e,c))∈actualOldNativeAllColorRowPatch432 step.hL hNM D h0 i.1)
    (P:ℕ)(hLift:∀x k,|T.lift x k|≤(P:ℤ))
    {TagB:Type}(member:Link M.val→TagB→I):
    let B:=5*step.L+12*P
    let w:=actualOldFineParentWeakSet432 (N:=N) step.L
      (nativeCenteredParent (m:=M.val) step.L i.1.1) (60*B+20)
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
  let q:=nativeCenteredParent (m:=M.val) step.L i.1.1
  let R:=60*(5*step.L+12*P)+20
  have hc:=actualOldNativeAllColorNoiseRowBond432 (hNM:=hNM) D h0 i e c he
  have hqe:toNativeSite e.1=q:=by
    rw [hc.2]
    exact actualOldNativePhysicalParentToNative432 step.L i.1.1
  have hnear:∀y,(y=e.1∨y=advance e.1 e.2)→nativeSupDist q (toNativeSite y)≤1:=by
    intro y hy
    rcases hy with rfl|rfl
    · rw [←hqe]
      simpa only [endSigned,List.length_nil] using (actualOldNativeWeakEndpointRadius432 e.1 ([]:List Step)).trans (by decide : (0:ℕ)≤1)
    · rw [←hqe]
      simpa [endSigned,stepEnd] using actualOldNativeWeakEndpointRadius432 e.1 [.inl e.2]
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
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllColorNoiseRowBond432
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveNoiseRowWeakBall432
