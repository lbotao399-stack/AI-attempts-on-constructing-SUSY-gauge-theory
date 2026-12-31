import Step05ActualOriginalFrameProofFaceBall432
import ActualOccupiedHeldPhysicalRepairPair432
import OriginalActualReplicaParent851

/-! The actual original randomly selected centered auxiliary tree
is NOT replaced by canonical paths. Register its literal centered
root and internal-edge property, enough to derive true lifted net
and the internal/crossing route SameLift conditions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualRepairRectCuts432
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]

def actualCenteredResidue432(L:ℕ)(x:ActualFiniteSU2OverlapU01.Site n):Index:=
  fun j=>((((coord x j).val+(L-1)/2)%L:ℕ):ℤ)-((L-1)/2:ℕ)

def actualCenteredRoot432 (L:ℕ)(q:NativeSite m):ActualFiniteSU2OverlapU01.Site n:=
  fromNativeSite (fun j=>((L*(q j).val:ℕ):ZMod n))

theorem actualCenteredRootResidue432(L:ℕ)(hL:0<L)(hn:n=L*m)(q:NativeSite m):
    actualCenteredResidue432 L (actualCenteredRoot432 (n:=n) L q)=0:=by
  funext i
  have hq:(q i).val<m:=ZMod.val_lt _
  have hmul:L*(q i).val<n:=by rw [hn];exact Nat.mul_lt_mul_of_pos_left hq hL
  have hv:(coord (actualCenteredRoot432 (n:=n) L q) i).val=L*(q i).val:=by
    apply (congrArg ZMod.val (fromNativeSiteCoord
      (fun j=>((L*(q j).val:ℕ):ZMod n)) i)).trans
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt hmul]
  have hh:(L-1)/2<L:=by omega
  unfold actualCenteredResidue432
  rw [hv,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh]
  simp

/-- The original centered modulus survives the physical wrap by
the exact divisor L|n; comparison is in integers, not ZMod only. -/
theorem actualCenteredResidueAdvance432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    actualCenteredResidue432 L (advance x j)=
      actualCenteredResidue432 L x+actualAxisUnit432 j-
      (if crosses L x j then (L:ℤ) else 0) • actualAxisUnit432 j:=by
  funext i
  by_cases hij:j=i
  · subst i
    let a:ℕ:=(coord x j).val
    let c:ℕ:=(L-1)/2
    let r:ℕ:=(a+c)%L
    have hr:r<L:=Nat.mod_lt _ hL
    have hval:(coord (advance x j) j).val=(a+1)%n:=by
      rw [coordAdvance]
      simp [a,Fin.val_add]
    have hwrap:(((a+1)%n+c)%L)=(a+c+1)%L:=by
      have hd:L∣n:=⟨m,hn⟩
      rw [←Nat.add_mod_mod _ _ L,Nat.mod_mod_of_dvd _ hd,Nat.add_mod_mod]
      congr 1;omega
    have hsum:((a+c+1)%L)=(r+1)%L:=by
      unfold r
      rw [Nat.add_mod_mod]
    have hcross:crosses L x j↔r+1=L:=by
      unfold crosses
      change L∣a+c+1↔r+1=L
      rw [Nat.dvd_iff_mod_eq_zero,hsum]
      constructor
      · intro hh
        by_contra hne
        have hlt:r+1<L:=by omega
        rw [Nat.mod_eq_of_lt hlt] at hh
        omega
      · intro hh;rw [hh,Nat.mod_self]
    simp only [actualCenteredResidue432,hval,hwrap,hsum,actualAxisUnit432,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    change (((r+1)%L:ℕ):ℤ)-(c:ℕ)=(r:ℤ)-(c:ℕ)+1-(if crosses L x j then (L:ℤ) else 0)*1
    by_cases hc:crosses L x j
    · have hh:=hcross.mp hc
      rw [if_pos hc,hh,Nat.mod_self]
      omega
    · have hh:r+1<L:=by have hz:=fun e=>hc (hcross.mpr e);omega
      rw [if_neg hc,Nat.mod_eq_of_lt hh]
      omega
  · simp [actualCenteredResidue432,coordAdvance,hij,actualAxisUnit432,Ne.symm hij]

/-- Original admissible forest path is internal for each actual
stored positive link, including reverse predecessor. -/
def actualCenteredRouteInternal432 (L:ℕ):
    ActualFiniteSU2OverlapU01.Site n→List Step→Prop
  | _,[]=>True
  | x,.inl j::p=>¬crosses L x j∧actualCenteredRouteInternal432 L (advance x j) p
  | x,.inr j::p=>¬crosses L (retreat x j) j∧actualCenteredRouteInternal432 L (retreat x j) p

theorem actualCenteredInternalNet432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (x:ActualFiniteSU2OverlapU01.Site n)(p:List Step)
    (hp:actualCenteredRouteInternal432 L x p):
    actualCenteredResidue432 L (endSigned x p)-actualCenteredResidue432 L x=
      actualPathLiftVector432 p:=by
  induction p generalizing x with
  | nil=>simp [endSigned,actualPathLiftVector432]
  | cons s p ih=>
    cases s with
    | inl j=>
      have hh:=ih (advance x j) hp.2
      have hs:=actualCenteredResidueAdvance432 (m:=m) L hL hn x j
      rw [if_neg hp.1,zero_smul,sub_zero] at hs
      simp only [endSigned,stepEnd,actualPathLiftVector432,actualStepLiftVector432]
      rw [←hh,hs]
      abel
    | inr j=>
      have hh:=ih (retreat x j) hp.2
      have hs:=actualCenteredResidueAdvance432 (m:=m) L hL hn (retreat x j) j
      rw [advance_retreat,if_neg hp.1,zero_smul,sub_zero] at hs
      simp only [endSigned,stepEnd,actualPathLiftVector432,actualStepLiftVector432]
      rw [←hh,hs]
      abel

/-- Exact adapter for the already selected original forest tag. The
current ActualAuxiliaryForestPaths type alone lacks these facts;
do not infer them from endpoint equality or replace the random tree. -/
structure ActualOriginalCenteredForestReceipt432 (L:ℕ)
    (F:ActualAuxiliaryForestPaths n):Prop where
  centered:∀x,F.root x=actualCenteredRoot432 (n:=n)
    L (nativeCenteredParent (m:=m) L x)
  internal:∀x,actualCenteredRouteInternal432 L (F.root x) (F.route x)
  depth:F.bound≤4*L

theorem actualOriginalForestLift432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:ActualAuxiliaryForestPaths n)(hF:ActualOriginalCenteredForestReceipt432 (m:=m) L F)
    (x:ActualFiniteSU2OverlapU01.Site n):
    actualPathLiftVector432 (F.route x)=actualCenteredResidue432 L x:=by
  have h:=actualCenteredInternalNet432 (m:=m) L hL hn (F.root x) (F.route x) (hF.internal x)
  rw [F.endpoint x,hF.centered x,actualCenteredRootResidue432 L hL hn,sub_zero] at h
  exact h.symm

theorem actualPathLiftAppend432(p q:List Step):
    actualPathLiftVector432 (p++q)=actualPathLiftVector432 p+actualPathLiftVector432 q:=by
  induction p with
  | nil=>simp [actualPathLiftVector432]
  | cons s p ih=>simp [actualPathLiftVector432,ih,add_assoc]

theorem actualPathLiftReverse432(p:List Step):
    actualPathLiftVector432 (reverseGaugeRoute p)= -actualPathLiftVector432 p:=by
  induction p with
  | nil=>simp [actualPathLiftVector432,reverseGaugeRoute]
  | cons s p ih=>
    rw [reverseGaugeRoute,actualPathLiftAppend432,ih]
    cases s <;> simp [reverseStep,actualPathLiftVector432,actualStepLiftVector432] <;> abel

theorem actualPathLiftSignedNet432(p:List Step)(j:Fin 4):
    actualPathLiftVector432 p j=signedNet p j:=by
  induction p with
  | nil=>simp [actualPathLiftVector432,signedNet]
  | cons s p ih=>
    simp only [actualPathLiftVector432,Pi.add_apply,ih,signedNet]
    cases s <;> simp [actualStepLiftVector432,actualAxisUnit432,List.count_cons] <;> omega

theorem actualPathLiftSame432(p q:List Step)
    (h:actualPathLiftVector432 p=actualPathLiftVector432 q):SameLift p q:=by
  intro j
  have hj:=congrFun h j
  rw [actualPathLiftSignedNet432,actualPathLiftSignedNet432] at hj
  unfold signedNet at hj
  omega

theorem actualPathLiftPositiveRun432(L:ℕ)(j:Fin 4):
    actualPathLiftVector432 (List.replicate L (.inl j))=(L:ℤ) • actualAxisUnit432 j:=by
  induction L with
  | zero=>simp [actualPathLiftVector432]
  | succ L ih=>
    simp [List.replicate_succ,actualPathLiftVector432,actualStepLiftVector432,ih]
    abel

/-- Internal raw link: same actual forest root, equal true lifted
route, using the unchanged selected random auxiliary paths. -/
theorem actualOriginalForestInternalSameLift432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:ActualAuxiliaryForestPaths n)(hF:ActualOriginalCenteredForestReceipt432 (m:=m) L F)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)(hnot:¬crosses L x j):
    F.root (advance x j)=F.root x ∧
      SameLift (F.route x++[.inl j]) (F.route (advance x j)):=by
  constructor
  · rw [hF.centered,hF.centered]
    congr 1
    funext i
    rw [parentAdvance L hn]
    simp [hnot]
  · apply actualPathLiftSame432
    rw [actualPathLiftAppend432,actualOriginalForestLift432 L hL hn F hF,
      actualOriginalForestLift432 L hL hn F hF]
    have h:=actualCenteredResidueAdvance432 (m:=m) L hL hn x j
    rw [if_neg hnot,zero_smul,sub_zero] at h
    simpa [actualPathLiftVector432,actualStepLiftVector432] using h.symm

def actualOriginalForestCrossingRoute432(F:ActualAuxiliaryForestPaths n)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):List Step:=
  F.route x++[.inl j]++reverseGaugeRoute (F.route (advance x j))

/-- Actual crossing route lift is L positive physical MID steps,
even for the original wrap, not merely equal torus endpoints. -/
theorem actualOriginalForestCrossingSameLift432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:ActualAuxiliaryForestPaths n)(hF:ActualOriginalCenteredForestReceipt432 (m:=m) L F)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)(hc:crosses L x j):
    SameLift (actualOriginalForestCrossingRoute432 F x j) (List.replicate L (.inl j)):=by
  apply actualPathLiftSame432
  unfold actualOriginalForestCrossingRoute432
  rw [actualPathLiftAppend432,actualPathLiftAppend432,actualPathLiftReverse432,
    actualOriginalForestLift432 L hL hn F hF,actualOriginalForestLift432 L hL hn F hF,
    actualPathLiftPositiveRun432]
  have h:=actualCenteredResidueAdvance432 (m:=m) L hL hn x j
  rw [if_pos hc] at h
  simp only [actualPathLiftVector432,actualStepLiftVector432,add_zero]
  rw [h]
  abel

theorem actualOriginalForestCrossingEndpoint432(F:ActualAuxiliaryForestPaths n)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    endSigned (F.root x) (actualOriginalForestCrossingRoute432 F x j)=F.root (advance x j):=by
  unfold actualOriginalForestCrossingRoute432
  rw [endSigned_append,endSigned_append,F.endpoint x]
  simp only [endSigned,stepEnd]
  rw [←F.endpoint (advance x j),actualGaugeReverseEnd]

theorem actualOriginalForestCrossingRoots432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (F:ActualAuxiliaryForestPaths n)(hF:ActualOriginalCenteredForestReceipt432 (m:=m) L F)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)(hc:crosses L x j):
    endSigned (F.root x) (List.replicate L (.inl j))=F.root (advance x j):=by
  rw [←actualSameLiftEnd (F.root x) _ _ (actualOriginalForestCrossingSameLift432 L hL hn F hF x j hc)]
  exact actualOriginalForestCrossingEndpoint432 F x j

end Step17Source.Occupied.Marked
