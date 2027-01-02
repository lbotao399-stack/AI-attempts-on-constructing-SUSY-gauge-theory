import Step05ActualNativePriorLeadingPhysicalTensor432
import Step05ActualNativePinnedLiftRootProductEventually432

/-! Literal inherited C3/C4 leading root coefficient stabilizes on the
same actual numbered physical labels. We retain every original prior
route and color/face and take root sum only once. The inherited
cover bank is still the actual old bank; its summation is separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators

def rawTopNativePriorLeadingPeriodizedC3Root432(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (q:Fin 3→RawTopNativeLiftedJetSlot432)(n:ℕ):ℝ:=
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  ∑x:Site N.val,rawTopNativeC3PriorLeadingRootTensor432 N x z f c (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))

def rawTopNativePriorLeadingPeriodizedC4Root432(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)
    (q:Fin 4→RawTopNativeLiftedJetSlot432)(n:ℕ):ℝ:=
  let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  ∑x:Site N.val,rawTopNativeC4PriorLeadingRootTensor432 N x z f c (fun t=>rawTopNativePeriodizeLiftJet432 (n:=N.val) (q t))

theorem rawTopNativePriorLeadingPeriodizedC3RootEventually432(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3)
    (q:Fin 3→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,rawTopNativePriorLeadingPeriodizedC3Root432 z f c q n=rawTopNativePriorLeadingPeriodizedC3Root432 z f c q b:=by
  obtain ⟨P,hP⟩:=rawTopNativePinnedPhysicalPolarProductSumEventually432 (fun _:Fin 3=>1)
    (fun t _=>q t) (rawTopDirectC3Route432 z) (fun t=>orderedFaceAxis (f t) 0) (fun t=>orderedFaceAxis (f t) 1) c 0 0
  refine ⟨2*P,?_⟩
  intro n hn
  letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  letI:NeZero (2*P+1):=⟨Nat.succ_ne_zero (2*P)⟩
  have h:=hP (n+1) (2*P+1) (by omega) (by omega)
  unfold rawTopNativePriorLeadingPeriodizedC3Root432 rawTopNativeC3PriorLeadingRootTensor432
  simp_rw [rawTopNativePriorLeadingLeafTensorEqPolar432]
  exact h

theorem rawTopNativePriorLeadingPeriodizedC4RootEventually432(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3)
    (q:Fin 4→RawTopNativeLiftedJetSlot432):
    ∃b:ℕ,∀n≥b,rawTopNativePriorLeadingPeriodizedC4Root432 z f c q n=rawTopNativePriorLeadingPeriodizedC4Root432 z f c q b:=by
  obtain ⟨P,hP⟩:=rawTopNativePinnedPhysicalPolarProductSumEventually432 (fun _:Fin 4=>1)
    (fun t _=>q t) (rawTopDirectC4Route432 z) (fun t=>orderedFaceAxis (f t) 0) (fun t=>orderedFaceAxis (f t) 1) c 0 0
  refine ⟨2*P,?_⟩
  intro n hn
  letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩
  letI:NeZero (2*P+1):=⟨Nat.succ_ne_zero (2*P)⟩
  have h:=hP (n+1) (2*P+1) (by omega) (by omega)
  unfold rawTopNativePriorLeadingPeriodizedC4Root432 rawTopNativeC4PriorLeadingRootTensor432
  simp_rw [rawTopNativePriorLeadingLeafTensorEqPolar432]
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingPeriodizedC3RootEventually432
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorLeadingPeriodizedC4RootEventually432
