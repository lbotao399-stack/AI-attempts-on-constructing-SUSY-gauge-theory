import Step05ActualNativePriorLeadingCoverMass432
import Step05ActualNativePriorQuarticCoverMass432
import Step05ActualNativeCrossPeriodCovPolarEventually432

/-! Fixed actual inherited cover word at one lifted physical root:
all true numbered leading and degree-two transported curvature
leaves stabilize on the exact same physical slots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Filter
theorem rawTopNativePriorLeadingFixedRootEventually432(x:LiftVector)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      (let N:ℕ+:=⟨b+1,Nat.succ_pos b⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  have h(i:Fin 3):=rawTopNativeCrossPeriodCovPolarEventually432 (k:=1) (fun _=>q i) x (rawTopDirectC3Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)
  choose P hP using h
  let B:=∑i:Fin 3,P i
  refine ⟨2*B,?_⟩
  intro n hn
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  let M:ℕ+:=⟨2*B+1,Nat.succ_pos _⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  unfold rawTopNativeC3PriorLeadingRootTensor432
  apply Finset.prod_congr rfl
  intro i _
  rw [rawTopNativePriorLeadingLeafTensorEqPolar432,rawTopNativePriorLeadingLeafTensorEqPolar432]
  have hi:P i≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  exact hP i (n+1) (2*B+1) (by omega) (by omega)

theorem rawTopNativePriorLeadingC4FixedRootEventually432(x:LiftVector)(z:Fin 3→LiftVector)
    (f:Fin 4→HistTwo)(c:Fin 4→Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC4PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      (let N:ℕ+:=⟨b+1,Nat.succ_pos b⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC4PriorLeadingRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  have h(i:Fin 4):=rawTopNativeCrossPeriodCovPolarEventually432 (k:=1) (fun _=>q i) x (rawTopDirectC4Route432 z i)
    (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i)
  choose P hP using h
  let B:=∑i:Fin 4,P i
  refine ⟨2*B,?_⟩
  intro n hn
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  let M:ℕ+:=⟨2*B+1,Nat.succ_pos _⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  unfold rawTopNativeC4PriorLeadingRootTensor432
  apply Finset.prod_congr rfl
  intro i _
  rw [rawTopNativePriorLeadingLeafTensorEqPolar432,rawTopNativePriorLeadingLeafTensorEqPolar432]
  have hi:P i≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  exact hP i (n+1) (2*B+1) (by omega) (by omega)

theorem rawTopNativePriorQuarticFixedRootEventually432(x:LiftVector)(z:Fin 2→LiftVector)
    (f:Fin 3→HistTwo)(c:Fin 3→Fin 3)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,
      (let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorQuarticRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
      (let N:ℕ+:=⟨b+1,Nat.succ_pos b⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
       rawTopNativeC3PriorQuarticRootTensor432 N (rawTopNativePeriodizeLiftSite432 (n:=N.val) x) z f c
         (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))):=by
  classical
  let v:=fun (j i:Fin 3)(t:Fin (rawTopNativePriorQuarticLeafDegree432 j i))=>
    if t.val=0 then q (Fin.castAdd 1 i) else q 3
  have h(a:Fin 3×Fin 3):=rawTopNativeCrossPeriodCovPolarEventually432 (v a.1 a.2) x (rawTopDirectC3Route432 z a.2)
    (orderedFaceAxis (f a.2) 0) (orderedFaceAxis (f a.2) 1) (c a.2)
  choose P hP using h
  let B:=∑a:Fin 3×Fin 3,P a
  refine ⟨2*B,?_⟩
  intro n hn
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  let M:ℕ+:=⟨2*B+1,Nat.succ_pos _⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  unfold rawTopNativeC3PriorQuarticRootTensor432 rawTopNativeC3PriorQuarticRootTensorTerm432
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  have hi:P (j,i)≤B:=Finset.single_le_sum (f:=P) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (j,i))
  have hh:=hP (j,i) (n+1) (2*B+1) (by omega) (by omega)
  change rawTopNativePriorQuarticLeafTensor432 N _ z f c j i
      (rawTopNativePriorQuarticLeafLabel432 N j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t)))=
    rawTopNativePriorQuarticLeafTensor432 M _ z f c j i
      (rawTopNativePriorQuarticLeafLabel432 M j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=M.val) (q t)))
  have heN:rawTopNativePriorQuarticLeafLabel432 N j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))=
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (v j i t)):=by
    funext t
    unfold rawTopNativePriorQuarticLeafLabel432 v
    split <;> rfl
  have heM:rawTopNativePriorQuarticLeafLabel432 M j i (fun t=>rawTopNativePeriodizeLiftJet432 (n:=M.val) (q t))=
      (fun t=>rawTopNativePeriodizeLiftJet432 (n:=M.val) (v j i t)):=by
    funext t
    unfold rawTopNativePriorQuarticLeafLabel432 v
    split <;> rfl
  rw [heN,heM]
  exact hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingFixedRootEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingC4FixedRootEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorQuarticFixedRootEventually432
