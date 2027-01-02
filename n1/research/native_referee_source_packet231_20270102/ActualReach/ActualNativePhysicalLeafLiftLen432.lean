import ActualNativePhysicalLiftLen432
import ActualNativePhysicalBareBlockReach432
import ActualNativePhysicalFinePathReach432
import ActualNativePhysicalBandReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

theorem actualNativePhysicalBareBlockLiftLen432(A:Config n→Op n)(U:Config n)(rad:ℕ)
    (hr:ActualOldNativeBareBlockRange432 A rad)(rm:Link n→List Read)(a:ℝ)
    (L:ℕ)(hL:0<L)(hn:n=L*m)(s:Read→NativeSite m)
    (hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalLiftLen432 (actualNativePhysicalBareBlockReach432 A U rad hr rm a L hL hn s hs):=by
  intro i j p hp
  have h:=actualNativePhysicalBareNonzeroRange432 A U rad hr rm a i j p hp
  have hd:actualOldNativeBareDistance432 i.1 j.1≤rad:=by rwa [actualOldNativeBareDistanceEqBlockDist432]
  change (∑q:Fin 4,((1:ℤ)*(toNativeSite j.1 q-toNativeSite i.1 q).valMinAbs).natAbs)≤32*(2*rad+5)^4
  have hR:∀q:Fin 4,(toNativeSite j.1 q-toNativeSite i.1 q).valMinAbs.natAbs≤rad:=by
    intro q
    have he:toNativeSite j.1 q-toNativeSite i.1 q=-(toNativeSite i.1 q-toNativeSite j.1 q):=by abel
    rw [he,ZMod.natAbs_valMinAbs_neg]
    exact (Finset.le_sup (f:=fun q:Fin 4=>((toNativeSite i.1 q-toNativeSite j.1 q).valMinAbs).natAbs) (Finset.mem_univ q)).trans hd
  rw [show (∑q:Fin 4,((1:ℤ)*(toNativeSite j.1 q-toNativeSite i.1 q).valMinAbs).natAbs)=
     (∑q:Fin 4,(toNativeSite j.1 q-toNativeSite i.1 q).valMinAbs.natAbs) by simp]
  calc
    _≤∑_:Fin 4,rad:=Finset.sum_le_sum (fun q _=>hR q)
    _=4*rad:=by simp
    _≤_:=by
      have h1:1≤2*rad+5:=by omega
      have hpow:2*rad+5≤(2*rad+5)^4:=by
        calc
          _=(2*rad+5)^1:=by simp
          _≤_:=pow_le_pow_right₀ h1 (by decide)
      omega

theorem actualNativePhysicalCorrectorLiftLen432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalLiftLen432 (actualNativePhysicalCorrectorReach432 W L hW hL hn ζ U cut rm a s hs):=by
  intro i j p hp
  change actualOldNativeBandLiftLength432 (actualOldNativeCompressionLift432 L hL i j p)≤
    (canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length
  rw [canonicalRoute_length]
  rfl

theorem actualNativePhysicalSmoothLiftLen432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=nativeCenteredParent (m:=m) L e.1):
    ActualNativePhysicalLiftLen432 (actualNativePhysicalSmoothReach432 L hL hn U cut rm a s hs):=by
  intro i j p hp
  change actualOldNativeBandLiftLength432 (actualOldNativeSmoothTotalOffset432 L p.1)≤
    (actualOldNativeSmoothPathRoute432 L p).length
  exact le_of_eq (actualOldNativeBandRouteLength432 (actualOldNativeSmoothTotalOffset432 L p.1,p.2)).symm

theorem actualNativePhysicalBandTransportLiftLen432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    ActualNativePhysicalLiftLen432 (actualNativePhysicalBandTransportReach432 F U cut rm stride hstride a s hs):=by
  intro i j p hp
  change actualOldNativeBandLiftLength432 (fun q=>(stride:ℤ)*p.1 q)≤stride*(actualOldNativeBandRoute432 p).length
  rw [actualOldNativeBandRouteLength432]
  unfold actualOldNativeBandLiftLength432
  simp only [Int.natAbs_mul,Int.natAbs_natCast,Finset.mul_sum]
  rfl

theorem actualNativePhysicalBandErrorLiftLen432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (U:Config m)(cut:NativeSite m)(η K:ℝ)(rm:Link m→List Read)(stride:ℕ)(hstride:0<stride)(a:ℝ)
    (s:Read→NativeSite m)(hs:∀e r,r∈rm e→s r=toNativeSite e.1):
    ActualNativePhysicalLiftLen432 (actualNativePhysicalBandErrorReach432 F U cut η K rm stride hstride a s hs):=by
  intro i j p hp
  change actualOldNativeBandLiftLength432 (fun q=>(stride:ℤ)*actualOldNativeBandTotalLift432 p.1 q)≤
    stride*((actualOldNativeBandJoinedRoute432 p.1).length+(actualOldNativeBandComparisonRoute432 p.1).length)
  have h:actualOldNativeBandLiftLength432 (actualOldNativeBandTotalLift432 p.1)=(actualOldNativeBandComparisonRoute432 p.1).length:=by
    unfold actualOldNativeBandComparisonRoute432
    rw [canonicalRoute_length]
    rfl
  have he:actualOldNativeBandLiftLength432 (fun q=>(stride:ℤ)*actualOldNativeBandTotalLift432 p.1 q)=
    stride*actualOldNativeBandLiftLength432 (actualOldNativeBandTotalLift432 p.1):=by
      unfold actualOldNativeBandLiftLength432
      simp only [Int.natAbs_mul,Int.natAbs_natCast,Finset.mul_sum]
  rw [he,h]
  exact Nat.mul_le_mul_left _ (by omega)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBareBlockLiftLen432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalSmoothLiftLen432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCorrectorLiftLen432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandTransportLiftLen432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalBandErrorLiftLen432
