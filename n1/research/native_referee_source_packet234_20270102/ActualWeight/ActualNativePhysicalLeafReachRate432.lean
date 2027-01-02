import ActualNativePhysicalLeafRate432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
theorem actualNativePhysicalBareBlockReachRate432(A:Config n→Op n)(U:Config n)(rad:ℕ)
    (hr:ActualOldNativeBareBlockRange432 A rad)(rm:Link n→List Read)(a ν:ℝ)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)
    (hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    let R:=actualNativePhysicalBareBlockReach432 A U rad hr rm a L hL hn s hs
    actualNativeStrengthenedWeight432 (actualOldNativeBarePhysicalBlockBank432 (A U) rad rm 1 a)
      (fun i j p=>(R.len i j p:ℝ)) ν=actualOldNativeBarePhysicalBlockBank432 (A U) rad rm 1 (a+ν):=by
  simpa only [actualNativePhysicalBareBlockReach432,Nat.cast_one,one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    actualNativePhysicalBareBlockRate432 (A U) rad rm 1 a ν
theorem actualNativePhysicalSmoothReachRate432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a ν:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    let R:=actualNativePhysicalSmoothReach432 L hL hn U cut rm a s hs
    actualNativeStrengthenedWeight432 (actualOldNativeSmoothColorColumn432 L hL hn U cut rm a)
      (fun i j p=>(R.len i j p:ℝ)) ν=actualOldNativeSmoothColorColumn432 L hL hn U cut rm (a+ν):=
  actualNativePhysicalSmoothRate432 L hL hn U cut rm a ν
theorem actualNativePhysicalCorrectorReachRate432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a ν:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    let R:=actualNativePhysicalCorrectorReach432 W L hW hL hn ζ U cut rm a s hs
    actualNativeStrengthenedWeight432 (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm a)
      (fun i j p=>(R.len i j p:ℝ)) ν=actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm (a+ν):=
  actualNativePhysicalCorrectorRate432 W L hW hL hn ζ U cut rm a ν
theorem actualNativePhysicalBandTransportReachRate432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a ν:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    let R:=actualNativePhysicalBandTransportReach432 F U cut rm stride hstride a s hs
    actualNativeStrengthenedWeight432 (actualOldNativeBandTransport432 F U cut rm stride a)
      (fun i j p=>(R.len i j p:ℝ)) ν=actualOldNativeBandTransport432 F U cut rm stride (a+ν):=by
  simpa only [actualNativePhysicalBandTransportReach432,Nat.cast_mul] using actualNativePhysicalBandTransportRate432 F U cut rm stride a ν
theorem actualNativePhysicalBandErrorReachRate432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a ν:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    let R:=actualNativePhysicalBandErrorReach432 F U cut η K rm stride hstride a s hs
    actualNativeStrengthenedWeight432 (actualOldNativeBandError432 F U cut η K rm stride a)
      (fun i j p=>(R.len i j p:ℝ)) ν=actualOldNativeBandError432 F U cut η K rm stride (a+ν):=by
  simpa only [actualNativePhysicalBandErrorReach432,Nat.cast_mul,Nat.cast_add] using
    actualNativePhysicalBandErrorRate432 F U cut η K rm stride a ν
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareBlockReachRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalSmoothReachRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCorrectorReachRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandTransportReachRate432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandErrorReachRate432
