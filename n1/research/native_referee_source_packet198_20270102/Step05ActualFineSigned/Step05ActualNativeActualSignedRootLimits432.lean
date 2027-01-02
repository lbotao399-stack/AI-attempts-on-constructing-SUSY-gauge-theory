import Step05ActualNativeSignedRootPeriodLimit432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter
set_option maxHeartbeats 1000000
theorem rawTopNativeActualSignedFineP3FixedRootCauchy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP3RootTensor432 steps row) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j))):=by
  exact rawTopNativeSignedAverageFixedRootLimit432 (fun n=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩;rawTopNativeFineP3RootTensor432 steps row) cut center h x q
    (rawTopNativeFineP3RootPhysicalCauchy432 J steps hA hJ κmin hmin hκ row hRow x)

theorem rawTopNativeActualSignedFineP4FixedRootCauchy432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (rawTopNativeFineP4RootTensor432 steps row) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j))):=by
  exact rawTopNativeSignedAverageFixedRootLimit432 (fun n=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩;rawTopNativeFineP4RootTensor432 steps row) cut center h x q
    (rawTopNativeFineP4RootPhysicalCauchy432 J steps hA hJ κmin hmin hκ row hRow x)

theorem rawTopNativeActualSignedC3PriorLeadingFixedRootCauchy432
    (η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)(hBank:rawTopActualC3PriorWeighted432 bank η)
    (cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 3→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorLeadingTensor432 (N:=N) bank) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j))):=by
  exact rawTopNativeSignedAverageFixedRootLimit432 (fun n=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩;rawTopNativeActualC3PriorLeadingTensor432 (N:=⟨n+1,Nat.succ_pos n⟩) bank) cut center h x q
    (rawTopNativeC3PriorLeadingFixedRootCauchy432 η hη bank hBank x)

theorem rawTopNativeActualSignedC4PriorLeadingFixedRootCauchy432
    (η:ℝ)(hη:0<η)(bank:RawTopDirectC4Bank432)(hBank:rawTopActualC4PriorWeighted432 bank η)
    (cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC4PriorLeadingTensor432 (N:=N) bank) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j))):=by
  exact rawTopNativeSignedAverageFixedRootLimit432 (fun n=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩;rawTopNativeActualC4PriorLeadingTensor432 (N:=⟨n+1,Nat.succ_pos n⟩) bank) cut center h x q
    (rawTopNativeC4PriorLeadingFixedRootCauchy432 η hη bank hBank x)

theorem rawTopNativeActualSignedC3PriorQuarticFixedRootCauchy432
    (η:ℝ)(hη:0<η)(bank:RawTopDirectC3Bank432)(hBank:rawTopActualC3PriorWeighted432 bank η)
    (cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(x:LiftVector)(q:Fin 4→RawTopNativeLiftedJetSlot432):
    CauchySeq (fun n:ℕ=>let N:ℕ+:=⟨n+1,Nat.succ_pos n⟩;letI:NeZero N.val:=⟨N.ne_zero⟩
      rawTopNativeSignedAverageRootTensor432 N (rawTopNativeActualC3PriorQuarticTensor432 (N:=N) bank) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))
        (h,rawTopNativePeriodizeLiftSite432 x) (fun j=>rawTopNativePeriodizeLiftJet432 (q j))):=by
  exact rawTopNativeSignedAverageFixedRootLimit432 (fun n=>letI:NeZero (n+1):=⟨Nat.succ_ne_zero n⟩;rawTopNativeActualC3PriorQuarticTensor432 (N:=⟨n+1,Nat.succ_pos n⟩) bank) cut center h x q
    (rawTopNativeC3PriorQuarticFixedRootCauchy432 η hη bank hBank x)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedFineP3FixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedFineP4FixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC3PriorLeadingFixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC4PriorLeadingFixedRootCauchy432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualSignedC3PriorQuarticFixedRootCauchy432
