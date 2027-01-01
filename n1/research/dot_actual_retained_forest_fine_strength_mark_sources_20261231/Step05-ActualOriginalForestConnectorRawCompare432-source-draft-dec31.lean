import Step05ActualOriginalCenteredForestLift432
import Step05ActualOriginalProtectedConnectorGroupMean432

/-! Actual original random auxiliary forest route vs literal actual
hard-two MID predictor's raw ordered connector. No new tree, no
new gauge sampling: both read identical physical held input. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
  XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualLocalRepairPathFit851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualRepairRectCuts432
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOriginalRawTreeLink432(V:Config n)(F:ActualAuxiliaryForestPaths n)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):SU2:=
  gaugeFrame (fun p=>(actualAuxiliaryUndoFrame V F p)⁻¹) V (x,j)

theorem actualOriginalRawTreeLinkRead432(V:Config n)(F:ActualAuxiliaryForestPaths n)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    actualOriginalRawTreeLink432 V F x j=
      signedTransport V (F.root x) (F.route x)*V (x,j)*
      (signedTransport V (F.root (advance x j)) (F.route (advance x j)))⁻¹:=by
  simp [actualOriginalRawTreeLink432,gaugeFrame,actualAuxiliaryUndoFrame,mul_assoc]

theorem actualOriginalForestCrossingTransport432(V:Config n)(F:ActualAuxiliaryForestPaths n)
    (x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4):
    signedTransport V (F.root x) (actualOriginalForestCrossingRoute432 F x j)=
      actualOriginalRawTreeLink432 V F x j:=by
  unfold actualOriginalForestCrossingRoute432
  rw [signedTransport_append,signedTransport_append,endSigned_append,F.endpoint x]
  simp only [signedTransport,endSigned,stepUnit,stepEnd,mul_one]
  rw [←F.endpoint (advance x j),actualSignedTransportReverse432,actualOriginalRawTreeLinkRead432]

def actualOriginalRawConnectorRoute432(lift:I→LiftVector)(σL σR:FrameOrder)
    (L:ℕ)(j:Fin 4)(u:I):List Step:=
  actualOrderedLiftRoute σL (lift u)++List.replicate L (.inl j)++
    reverseGaugeRoute (actualOrderedLiftRoute σR (lift u))

theorem actualOrderedRouteLiftVector432(lift:I→LiftVector)(σ:FrameOrder)(u:I):
    actualPathLiftVector432 (actualOrderedLiftRoute σ (lift u))=lift u:=by
  funext j
  rw [actualPathLiftSignedNet432,actualOrderedLiftNet]

theorem actualOriginalRawConnectorSameLift432(lift:I→LiftVector)(σL σR:FrameOrder)
    (L:ℕ)(j:Fin 4)(u:I):
    SameLift (actualOriginalRawConnectorRoute432 lift σL σR L j u)
      (List.replicate L (.inl j)):=by
  apply actualPathLiftSame432
  unfold actualOriginalRawConnectorRoute432
  rw [actualPathLiftAppend432,actualPathLiftAppend432,actualPathLiftReverse432,
    actualOrderedRouteLiftVector432,actualOrderedRouteLiftVector432]
  abel

theorem actualConnectorEndpointSwap432(root:ActualFiniteSU2OverlapU01.Site n)
    (lift:I→LiftVector)(σL σR:FrameOrder)(L:ℕ)(j:Fin 4)(u:I):
    endSigned (endSigned root (actualOrderedLiftRoute σL (lift u))) (List.replicate L (.inl j))=
      endSigned (endSigned root (List.replicate L (.inl j))) (actualOrderedLiftRoute σR (lift u)):=by
  rw [←endSigned_append,←endSigned_append]
  apply actualSameLiftEnd
  apply actualPathLiftSame432
  rw [actualPathLiftAppend432,actualPathLiftAppend432,
    actualOrderedRouteLiftVector432,actualOrderedRouteLiftVector432]
  abel

/-- Literal current raw connector matrix is exactly the ordered raw
path above when the actual ordered offset member and the original
centered crossing endpoints are registered. -/
theorem actualOriginalRawConnectorTransport432
    (U:Config n)(a:ActualFrameInput n)(rootL rootR:ActualFiniteSU2OverlapU01.Site n)
    (lift:I→LiftVector)(σL σR:FrameOrder)(L J:ℕ)(j:Fin 4)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J)
    (hOffset:lift (member d)=actualFirstVariableOffset L J d)
    (hRight:endSigned rootL (List.replicate L (.inl j))=rootR):
    signedTransport (actualFramePhysicalField432 U a) rootL
      (actualOriginalRawConnectorRoute432 lift σL σR L j (member d))=
    actualFirstRawProtectedConnectorGroup432 U rootL rootR lift σL σR a L J j member d:=by
  unfold actualOriginalRawConnectorRoute432
  rw [signedTransport_append,signedTransport_append,endSigned_append,
    actualConnectorEndpointSwap432,hRight,actualSignedTransportReverse432]
  unfold actualFirstRawProtectedConnectorGroup432
  rw [actualOrderedRouteEndpoint,hOffset]

/-- Same actual original selected forest crossing and actual raw
connector. Guard covers only true proof-only finite face ball; no
new numerator or independent selected measure. -/
theorem actualOriginalForestRawConnectorPrice432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(F:ActualAuxiliaryForestPaths n)
    (hF:ActualOriginalCenteredForestReceipt432 (m:=m) L F)
    (U:Config n)(a:ActualFrameInput n)(x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)
    (hc:crosses L x j)(lift:I→LiftVector)(σL σR:FrameOrder)(J:ℕ)
    (member:ActualFirstVariableOffsetChoice L J→I)(d:ActualFirstVariableOffsetChoice L J)
    (hOffset:lift (member d)=actualFirstVariableOffset L J d)
    (B:ℕ)(hB:∑i:Fin 4,(lift (member d) i).natAbs≤B)
    (τ:ℝ)(hτ:0≤τ)
    (hWeak:∀f:FaceLabel n,toNativeSite f.1∈actualSiteBall (10*L+4*B+1)
      (toNativeSite (F.root x))→
      chord (plaquetteGroup (actualFramePhysicalField432 U a) f.1 f.2.1 f.2.2)≤τ):
    chord (actualFirstRawProtectedConnectorGroup432 U (F.root x) (F.root (advance x j))
      lift σL σR a L J j member d*
      (actualOriginalRawTreeLink432 (actualFramePhysicalField432 U a) F x j)⁻¹)≤
      2*((10*L+4*B+1:ℕ):ℝ)^2*τ:=by
  let p:=actualOriginalForestCrossingRoute432 F x j
  let q:=actualOriginalRawConnectorRoute432 lift σL σR L j (member d)
  have hSame:SameLift p q:=by
    intro i
    have h0:=actualOriginalForestCrossingSameLift432 L hL hn F hF x j hc i
    have h1:=actualOriginalRawConnectorSameLift432 lift σL σR L j (member d) i
    omega
  have hLenP:p.length≤8*L+1:=by
    unfold p actualOriginalForestCrossingRoute432
    simp only [List.length_append,List.length_singleton]
    have h0:=F.length_bound x
    have h1:=F.length_bound (advance x j)
    have hh:=hF.depth
    have hrev:(reverseGaugeRoute (F.route (advance x j))).length=(F.route (advance x j)).length:=by
      induction F.route (advance x j) with
      | nil=>rfl
      | cons s p ih=>simp [reverseGaugeRoute,ih]
    rw [hrev]
    omega
  have hLenQ:q.length≤2*B+L:=by
    unfold q actualOriginalRawConnectorRoute432
    simp only [List.length_append,List.length_replicate]
    have hrev:(reverseGaugeRoute (actualOrderedLiftRoute σR (lift (member d)))).length=
      (actualOrderedLiftRoute σR (lift (member d))).length:=by
      induction actualOrderedLiftRoute σR (lift (member d)) with
      | nil=>rfl
      | cons s p ih=>simp [reverseGaugeRoute,ih]
    rw [hrev,actualOrderedLiftRouteLength432,actualOrderedLiftRouteLength432]
    omega
  have hLocal:∀f∈chainFaces (F.root x) (actualLocalSameLiftProgram432 p q hSame),
      chord (plaquetteGroup (actualFramePhysicalField432 U a) f.1 f.2.1 f.2.2)≤τ:=by
    intro f hf
    apply hWeak
    apply actualSiteBallMono432 (show p.length+2*q.length≤10*L+4*B+1 by omega)
    exact actualSameLiftFaceBall432 _ _ _ _ _ hf
  have h:=actualLocalSameLiftBound432 (actualFramePhysicalField432 U a) (F.root x) p q hSame τ hτ hLocal
  rw [show signedTransport (actualFramePhysicalField432 U a) (F.root x) p=
      actualOriginalRawTreeLink432 (actualFramePhysicalField432 U a) F x j from
      actualOriginalForestCrossingTransport432 _ _ _ _,
    show signedTransport (actualFramePhysicalField432 U a) (F.root x) q=
      actualFirstRawProtectedConnectorGroup432 U (F.root x) (F.root (advance x j)) lift σL σR
        a L J j member d from actualOriginalRawConnectorTransport432 U a _ _ _ _ _ _ _ _ _ _
          hOffset (actualOriginalForestCrossingRoots432 L hL hn F hF x j hc)] at h
  rw [←XuGap.ActualRepairPathCompatibility851.chordInv, mul_inv_rev,inv_inv] at h
  have hD:((p.length+2*q.length:ℕ):ℝ)≤(10*L+4*B+1:ℕ):=by exact_mod_cast (show p.length+2*q.length≤10*L+4*B+1 by omega)
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) hτ])

/-- Original internal link compares to actual replica identity on
one true centered root. No independent predictor discrepancy. -/
theorem actualOriginalForestInternalPrice432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(F:ActualAuxiliaryForestPaths n)
    (hF:ActualOriginalCenteredForestReceipt432 (m:=m) L F)
    (V:Config n)(x:ActualFiniteSU2OverlapU01.Site n)(j:Fin 4)
    (hnot:¬crosses L x j)(τ:ℝ)(hτ:0≤τ)
    (hWeak:∀f:FaceLabel n,toNativeSite f.1∈actualSiteBall (12*L+1)
      (toNativeSite (F.root x))→chord (plaquetteGroup V f.1 f.2.1 f.2.2)≤τ):
    chord (actualOriginalRawTreeLink432 V F x j)≤2*((12*L+1:ℕ):ℝ)^2*τ:=by
  let p:=F.route x++[.inl j]
  let q:=F.route (advance x j)
  have hSame:=actualOriginalForestInternalSameLift432 L hL hn F hF x j hnot
  have hLen:p.length+2*q.length≤12*L+1:=by
    unfold p q
    simp only [List.length_append,List.length_singleton]
    have h0:=F.length_bound x
    have h1:=F.length_bound (advance x j)
    have hh:=hF.depth
    omega
  have hLocal:∀f∈chainFaces (F.root x) (actualLocalSameLiftProgram432 p q hSame.2),
      chord (plaquetteGroup V f.1 f.2.1 f.2.2)≤τ:=by
    intro f hf
    apply hWeak
    apply actualSiteBallMono432 hLen
    exact actualSameLiftFaceBall432 _ _ _ _ _ hf
  have h:=actualLocalSameLiftBound432 V (F.root x) p q hSame.2 τ hτ hLocal
  unfold p q at h
  rw [signedTransport_append,F.endpoint x,←hSame.1] at h
  simp only [signedTransport,stepUnit,mul_one] at h
  rw [←actualOriginalRawTreeLinkRead432] at h
  have hD:((p.length+2*q.length:ℕ):ℝ)≤(12*L+1:ℕ):=by exact_mod_cast hLen
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) hτ])

end Step17Source.Occupied.Marked
