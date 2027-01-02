import Step05ActualNativePriorQuarticNumberedLeaf432
import Step05ActualNativePinnedLiftRootProductEventually432

/-! Actual inherited C3 quartic root sum: one original leaf has degree2,
other two degree1, the true fourth numbered mark enters exactly the
selected leaf. Each of three actual placements stabilizes with the
same physical root and complete local finite boxes. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter

def rawTopNativePriorQuarticLiftedLabel432(j i:Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432)
    (t:Fin (rawTopNativePriorQuarticLeafDegree432 j i)):RawTopNativeLiftedJetSlot432:=
  if t.val=0 then q (Fin.castAdd 1 i) else q 3

def rawTopNativePriorQuarticPeriodizedRootTerm432(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (q:Fin 4→RawTopNativeLiftedJetSlot432)(j:Fin 3)(n:ℕ):ℝ:=
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  ∑x:Site N.val,rawTopNativeC3PriorQuarticRootTensorTerm432 N x z f c j (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))

def rawTopNativePriorQuarticPeriodizedRoot432(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (q:Fin 4→RawTopNativeLiftedJetSlot432)(n:ℕ):ℝ:=
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  ∑x:Site N.val,rawTopNativeC3PriorQuarticRootTensor432 N x z f c (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))

theorem rawTopNativePriorQuarticPeriodizedRootTermEventually432(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (q:Fin 4→RawTopNativeLiftedJetSlot432)(j:Fin 3):
    ∃b:ℕ,∀n≥b,rawTopNativePriorQuarticPeriodizedRootTerm432 z f c q j n=
      rawTopNativePriorQuarticPeriodizedRootTerm432 z f c q j b:=by
  let k:=rawTopNativePriorQuarticLeafDegree432 j
  let v:=fun i=>rawTopNativePriorQuarticLiftedLabel432 j i q
  let s:Fin (k 0):=⟨0,by unfold k rawTopNativePriorQuarticLeafDegree432;split <;> omega⟩
  obtain ⟨P,hP⟩:=rawTopNativePinnedPhysicalPolarProductSumEventually432 k v (rawTopDirectC3Route432 z)
    (fun i=>orderedFaceAxis (f i) 0) (fun i=>orderedFaceAxis (f i) 1) c 0 s
  refine ⟨2*P,?_⟩
  intro n hn
  letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  letI:NeZero (2*P+1):=⟨Nat.succ_ne_zero (2*P)⟩
  have h:=hP (n+1) (2*P+1) (by omega) (by omega)
  have hEq(m:ℕ):rawTopNativePriorQuarticPeriodizedRootTerm432 z f c q j m=
      (letI:NeZero (m+1):=⟨Nat.succ_ne_zero m⟩
        ∑x:Site (m+1),rawTopNativePinnedPhysicalPolarProduct432 k v (rawTopDirectC3Route432 z)
          (fun i=>orderedFaceAxis (f i) 0) (fun i=>orderedFaceAxis (f i) 1) c x):=by
    let Nm:ℕ+:=⟨m+1,Nat.succ_pos m⟩
    letI:NeZero (m+1):=⟨Nat.succ_ne_zero m⟩
    change (∑x:Site (m+1),rawTopNativeC3PriorQuarticRootTensorTerm432 Nm x z f c j
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=m+1) (q t)))=_
    unfold rawTopNativeC3PriorQuarticRootTensorTerm432 rawTopNativePinnedPhysicalPolarProduct432
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.prod_congr rfl
    intro i _
    unfold rawTopNativePriorQuarticLeafTensor432 rawTopDirectC3Leaf432 rawTopNativePinnedPhysicalPolar432
    congr 1
    funext t
    unfold rawTopNativePriorQuarticLeafLabel432 v rawTopNativePriorQuarticLiftedLabel432
    split <;> rfl
  rw [hEq,hEq]
  exact h

theorem rawTopNativePriorQuarticPeriodizedRootEventually432(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (q:Fin 4→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,rawTopNativePriorQuarticPeriodizedRoot432 z f c q n=
      rawTopNativePriorQuarticPeriodizedRoot432 z f c q b:=by
  classical
  let b:=fun j=>Classical.choose (rawTopNativePriorQuarticPeriodizedRootTermEventually432 z f c q j)
  let K:=∑j:Fin 3,rawTopNativePriorQuarticPeriodizedRootTerm432 z f c q j (b j)
  let B:=∑j:Fin 3,b j
  have hK(n:ℕ)(hn:B≤n):rawTopNativePriorQuarticPeriodizedRoot432 z f c q n=K:=by
    unfold rawTopNativePriorQuarticPeriodizedRoot432 rawTopNativeC3PriorQuarticRootTensor432 K
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have hBj:b j≤B:=by
      unfold B
      exact Finset.single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
    have hs:=Classical.choose_spec (rawTopNativePriorQuarticPeriodizedRootTermEventually432 z f c q j) n (hBj.trans hn)
    exact hs
  exact ⟨B,fun n hn=>(hK n hn).trans (hK B le_rfl).symm⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticPeriodizedRootTermEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticPeriodizedRootEventually432
