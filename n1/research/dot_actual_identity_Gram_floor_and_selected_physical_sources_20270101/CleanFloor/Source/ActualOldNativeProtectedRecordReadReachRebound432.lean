import ActualOldNativeRouteReadReachRebound432
import ActualFirstRecordRootedBondReadBoundRebound432

/-! Every actual original all-order preliminary, pair and ordered
J-fold connector read has a physical short lift from the left root.
Both true positive stored endpoints, including negative predecessor,
are included. The finite radius is from the literal same record. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]
theorem actualOldOrderedLiftRouteLenEq432(σ:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute σ z).length=(canonicalRoute z).length:=by
  rw [canonicalRoute_length]
  calc
    _=∑k:Fin 4,(z (σ k)).natAbs:=by
      simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,add_assoc]
    _=_:=Equiv.sum_comp σ (fun k:Fin 4=>(z k).natAbs)

theorem actualOldNativeFrameAllReadReach432
    (root:Site n)(lift:I→LiftVector)(C K:ℕ)
    (hC:∀x,(canonicalRoute (lift x)).length≤C)
    (hK:∀x y o,(actualOrderedLiftRoute o (lift y-lift x)).length≤K)
    (e:Link n)(he:e∈actualFrameAllOrderTestReads root lift):
    actualOldNativeReach432 root e.1 (C+K)∧
      actualOldNativeReach432 root (advance e.1 e.2) (C+K):=by
  classical
  unfold actualFrameAllOrderTestReads at he
  rcases Finset.mem_union.mp he with hp|hp
  · unfold actualAllOrderPreliminaryReads at hp
    obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hx
    have h:=actualOldNativeReadEndpointsReach432 root (actualOrderedLiftRoute o (lift x)) e (List.mem_toFinset.mp ho)
    have hb: (actualOrderedLiftRoute o (lift x)).length≤C+K:=by rw [actualOldOrderedLiftRouteLenEq432]; exact (hC x).trans (Nat.le_add_right C K)
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ h.1 hb,actualOldNativeReachMonotone432 _ _ _ _ h.2 hb⟩
  · unfold actualAllOrderPairReads at hp
    obtain ⟨x,_,hx⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨y,_,hy⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨o,_,ho⟩:=Finset.mem_biUnion.mp hy
    let q:=endSigned root (canonicalRoute (lift x))
    let p:=actualOrderedLiftRoute o (lift y-lift x)
    have h:=actualOldNativeReadEndpointsReach432 q p e (List.mem_toFinset.mp ho)
    have hpre:actualOldNativeReach432 root q C:=⟨canonicalRoute (lift x),hC x,rfl⟩
    have h1:=actualOldNativeReachMonotone432 _ _ _ _ h.1 (hK x y o)
    have h2:=actualOldNativeReachMonotone432 _ _ _ _ h.2 (hK x y o)
    exact ⟨actualOldNativeReachTrans432 _ _ _ _ _ hpre h1,actualOldNativeReachTrans432 _ _ _ _ _ hpre h2⟩
end
section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

def actualOldRecordSiteLiftMax432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J):ℕ:=
  Finset.univ.sup (fun x:I=>(canonicalRoute (D.lift x)).length)

theorem actualOldRecordSiteLiftCap432(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(x:I):
    (canonicalRoute (D.lift x)).length≤actualOldRecordSiteLiftMax432 D:=
  Finset.le_sup (f:=fun u:I=>(canonicalRoute (D.lift u)).length) (Finset.mem_univ x)

theorem actualOldNativeProtectedRecordReadReach432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(e:Link N.val)
    (he:e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
    actualOldNativeReach432 D.rootL e.1 (L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D)∧
    actualOldNativeReach432 D.rootL (advance e.1 e.2) (L+actualOldRecordSiteLiftMax432 D+actualFirstRecordPairMax432 D):=by
  classical
  let C:=actualOldRecordSiteLiftMax432 D
  let K:=actualFirstRecordPairMax432 D
  have hroot:actualOldNativeReach432 D.rootL D.rootR L:=⟨List.replicate L (.inl D.axis),by simp,D.rootSpacing⟩
  unfold actualFirstProtectedCompleteMidReads432 at he
  rcases Finset.mem_union.mp he with he|he
  · rcases Finset.mem_union.mp he with he|he
    · have h:=actualOldNativeFrameAllReadReach432 D.rootL D.lift C K
        (actualOldRecordSiteLiftCap432 D) (actualFirstRecordPairLengthCap432 D) e he
      exact ⟨actualOldNativeReachMonotone432 _ _ _ _ h.1 (by omega),
        actualOldNativeReachMonotone432 _ _ _ _ h.2 (by omega)⟩
    · have h:=actualOldNativeFrameAllReadReach432 D.rootR D.lift C K
        (actualOldRecordSiteLiftCap432 D) (actualFirstRecordPairLengthCap432 D) e he
      have h1:=actualOldNativeReachTrans432 _ _ _ _ _ hroot h.1
      have h2:=actualOldNativeReachTrans432 _ _ _ _ _ hroot h.2
      simpa [C,K,Nat.add_assoc] using And.intro h1 h2
  · obtain ⟨d,_,hd⟩:=Finset.mem_biUnion.mp he
    let q:=endSigned D.rootL (canonicalRoute (D.lift (D.member d)))
    have hp:actualOldNativeReach432 D.rootL q C:=⟨canonicalRoute (D.lift (D.member d)),actualOldRecordSiteLiftCap432 D _,rfl⟩
    have hm:e∈actualRouteReads q (List.replicate L (.inl D.axis)):=by
      dsimp [q]
      rw [D.memberLift]
      exact List.mem_toFinset.mp hd
    have h:=actualOldNativeReadEndpointsReach432 q (List.replicate L (.inl D.axis)) e hm
    have h1:=actualOldNativeReachTrans432 _ _ _ _ _ hp h.1
    have h2:=actualOldNativeReachTrans432 _ _ _ _ _ hp h.2
    exact ⟨actualOldNativeReachMonotone432 _ _ _ _ h1 (by simp [C,K]; omega),
      actualOldNativeReachMonotone432 _ _ _ _ h2 (by simp [C,K]; omega)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeProtectedRecordReadReach432
