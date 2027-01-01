import ActualOldNativeOriginalRawTransformedQPathChord432
import ActualOldNativeAnyNoiseBondSharpParentBall432
import ActualPaperNativeOrderedReplicaPathCrossingPrice432
import ActualOldNativeRawTransformedQChord432
import ActualOldNativeCommonFrameHeldCopyWeakBall432
import ActualOldNativeAnyNoiseBondWeakBall432
import ActualOldNativeReplicaParentGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance b1NoBadSharpQn : NeZero N.val:=⟨N.ne_zero⟩
local instance b1NoBadSharpQm : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1NoBadSharpQD : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (V:Config M.val)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
local notation "Kp" P:arg =>step.L+8*P
local notation "Dp" P:arg =>2*((Kp P)/step.L)+3
local notation "delt" P:arg tc:arg =>6*tc*(2*((Dp P:ℕ):ℝ)+2)
local notation "eps" P:arg tc:arg =>(((Kp P)/step.L+4:ℕ):ℝ)*(delt P tc)
/-- Same original copied predictor discrepancy, charging actual crossing
occurrences only. Constants depend on P/L rather than P or fine K. -/
theorem actualOldNativeCopiedPredictorNoiseDefectSharpLocal432
    (e:Link M.val)(P:ℕ)(hLift:∀i k,|T.lift i k|≤(P:ℤ))
    (tc:ℝ)(htc:0≤tc)
    (hPeriod:2*(Dp P)+2<M.val)
    (hSmall:3*(eps P tc)<1)(hPass:3*(eps P tc)<δF)
    (hFace:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,nativeSupDist (toNativeSite e.1) (toNativeSite x)≤Dp P+2→
      ∀i j:Fin 4,chord (plaquetteGroup V x i j)≤tc):
    chord (V e*(Qbar e)⁻¹)≤delt P tc+50*(eps P tc):=by
  classical
  let K:=Kp P
  let D:=Dp P
  let δ:=delt P tc
  let ε:=eps P tc
  let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 e.1 D) V
  let gf:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x)
  let Vg:=actualOldLocalGaugeField432 g V
  let Ug:=actualOldLocalGaugeField432 gf Ubar
  have hcopy:Ug=centeredReplica (n:=N.val) step.L Vg:=
    (actualOldNativeReplicaParentGauge432 step.L hNM V g).symm
  have hd:0≤δ:=by dsimp [δ];positivity
  have he:0≤ε:=by dsimp [ε];positivity
  have hball:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM e.1 D hPeriod V tc htc hFace
  have hc (f:Link N.val)(hf:f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite e.1) D):
      chord (Vg (physicalParent (m:=M.val) step.L f.1,f.2))≤δ:=by
    apply hball.2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have hP:toNativeSite (physicalParent (m:=M.val) step.L f.1)=nativeCenteredParent (m:=M.val) step.L f.1:=by
      funext i;exact fromNativeSiteCoord _ i
    change nativeSupDist (toNativeSite e.1) (toNativeSite (physicalParent (m:=M.val) step.L f.1))≤D
    rw [hP]
    exact (Finset.mem_filter.mp hf).2
  obtain ⟨hPLen,hPair,hRoot⟩:=actualOldNativeSharedLiftWeakPathCap432 T P hLift
  obtain ⟨hP,hR,hS⟩:=actualOldNativeAnyNoiseBondSharpParentBall432 (hNM:=hNM) T e P hLift member
  have hp:∀y∈({e.1,advance e.1 e.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)),∀i j o,chord (rawPair432 G Ug y i j o)≤ε:=by
    intro y hy i j o
    unfold rawPair432
    rw [hcopy]
    exact actualPaperOrderedReplicaPathChord432 step.L step.hL hNM Vg
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift i))) o (T.lift j-T.lift i)
      K (hPair i j o) δ hd (fun f hf _=>hc f (hP y (by simpa using hy) i j o f hf))
  have hrp:∀y∈({e.1,advance e.1 e.2}:Finset (XuGap.ActualFiniteSU2OverlapU01.Site M.val)),∀i o,chord (rawRoot432 G Ug y i o)≤ε:=by
    intro y hy i o
    unfold rawRoot432
    rw [hcopy,actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y]
    exact actualPaperOrderedReplicaPathChord432 step.L step.hL hNM Vg (fineCenter step.L step.hL hNM y)
      o (T.lift i) K (hRoot i o) δ hd (fun f hf _=>hc f (hR y (by simpa using hy) i o f hf))
  have hline:∀j:TagB,chord (signedTransport Ug ((G).site e.1 ((G).sampleLeft e j)) (List.replicate step.L (.inl e.2)))≤ε:=by
    intro j
    let x:=endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (T.lift (member e j)))
    let p:=List.replicate step.L (Sum.inl e.2:Step)
    change chord (signedTransport Ug x p)≤ε
    rw [hcopy]
    have hax:axisRoute e.2 (step.L:ℤ)=p:=by simp [axisRoute,p]
    have hbound:=actualPaperReplicaPathCrossingChord432 step.L Vg x p δ hd
      (fun f hf _=>hc f (hS j f hf))
    have hcount:actualPaperReplicaPathCrossingReads432 step.L x p≤K/step.L+4:=by
      rw [←hax,actualPaperReplicaAxisReadCount432]
      have hN:=actualPaperSignedAxisCountGeneral432 step.L step.hL hNM x e.2 (step.L:ℤ)
      rw [Int.natAbs_natCast,Nat.div_self step.hL] at hN
      exact hN.trans ((by decide : 2≤4).trans (Nat.le_add_left 4 (K/step.L)))
    exact hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hd)
  have hQ:=actualOldNativeOriginalRawTransformedQPathChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    gf Ubar a b hδQ e ε he hSmall hPass hp hrp hline
  have hl:gf (fineCenter step.L step.hL hNM e.1)=g e.1:=by dsimp [gf];rw [fineCenterParent]
  have hr:gf (fineCenter step.L step.hL hNM (advance e.1 e.2))=g (advance e.1 e.2):=by dsimp [gf];rw [fineCenterParent]
  rw [hl,hr] at hQ
  let Qg:=actualOldLocalGaugeField432 g Qbar e
  have hQ':chord Qg≤50*ε:=hQ
  have hV:chord (Vg e)≤δ:=hball.2 e (by simp [actualOldCoarseWeakSet432,nativeSupSelf])
  have hRel:chord (Vg e*Qg⁻¹)=chord (V e*(Qbar e)⁻¹):=by
    unfold Vg Qg actualOldLocalGaugeField432
    rw [show (g e.1*V e*(g (advance e.1 e.2))⁻¹)*(g e.1*Qbar e*(g (advance e.1 e.2))⁻¹)⁻¹=
      g e.1*(V e*(Qbar e)⁻¹)*(g e.1)⁻¹ by group,chordConj]
  rw [←hRel]
  have hm:=nativeChordMul (Vg e) Qg⁻¹
  rw [chordInv] at hm
  exact hm.trans (add_le_add hV hQ')

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedPredictorNoiseDefectSharpLocal432
