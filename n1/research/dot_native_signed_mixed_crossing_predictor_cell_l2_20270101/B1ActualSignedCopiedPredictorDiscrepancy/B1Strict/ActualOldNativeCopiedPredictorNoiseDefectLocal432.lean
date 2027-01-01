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
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance b1NoBadQn : NeZero N.val:=⟨N.ne_zero⟩
local instance b1NoBadQm : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1NoBadQD : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (V:Config M.val)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
/-- Same actual idH predictor and held coarse field are close on a
genuine NoBad coarse rectangle. Only the local physical coarse face
chord hypothesis remains here; selected flag geometry pays it next. -/
theorem actualOldNativeCopiedPredictorNoiseDefectLocal432
    (e:Link M.val)(P:ℕ)(hLift:∀i k,|T.lift i k|≤(P:ℤ))
    (tc:ℝ)(htc:0≤tc)
    (hPeriod:2*(60*(5*step.L+12*P)+20)+2<M.val)
    (hSmall:3*((step.L+8*P:ℕ):ℝ)*(6*tc*(2*((60*(5*step.L+12*P)+20:ℕ):ℝ)+2))<1)
    (hPass:3*((step.L+8*P:ℕ):ℝ)*(6*tc*(2*((60*(5*step.L+12*P)+20:ℕ):ℝ)+2))<δF)
    (hFace:∀x:XuGap.ActualFiniteSU2OverlapU01.Site M.val,nativeSupDist (toNativeSite e.1) (toNativeSite x)≤60*(5*step.L+12*P)+22→
      ∀i j:Fin 4,chord (plaquetteGroup V x i j)≤tc):
    chord (V e*(Qbar e)⁻¹)≤(1+50*((step.L+8*P:ℕ):ℝ))*(6*tc*(2*((60*(5*step.L+12*P)+20:ℕ):ℝ)+2)):=by
  classical
  let D:=60*(5*step.L+12*P)+20
  let K:=step.L+8*P
  let δ:=6*tc*(2*(D:ℝ)+2)
  let g:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 e.1 D) V
  let gf:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>g (physicalParent (m:=M.val) step.L x)
  have hd:0≤δ:=by dsimp [δ];positivity
  have hball:=actualOldNativeCommonFrameHeldCopyWeakBall432 (N:=N) (M:=M) step hNM e.1 D hPeriod V tc htc
    (fun x hx i j=>hFace x (by simpa [D] using hx) i j)
  obtain ⟨hPLen,hPair,hRoot⟩:=actualOldNativeSharedLiftWeakPathCap432 T P hLift
  obtain ⟨hP,hR,hS⟩:=actualOldNativeAnyNoiseBondWeakBall432 (hNM:=hNM) T e P hLift member
  have hQ:=actualOldNativeOriginalRawTransformedQChord432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    gf Ubar a b hδQ e K δ hd hSmall hPass hPLen hPair hRoot
      (fun y hy i j o f hf=>hball.1 f (hP y (by simpa using hy) i j o f hf))
      (fun y hy i o f hf=>by
        rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y] at hf
        exact hball.1 f (hR y (by simpa using hy) i o f hf))
      (fun j f hf=>hball.1 f (hS j f hf))
  have hl:gf (fineCenter step.L step.hL hNM e.1)=g e.1:=by dsimp [gf];rw [fineCenterParent]
  have hr:gf (fineCenter step.L step.hL hNM (advance e.1 e.2))=g (advance e.1 e.2):=by dsimp [gf];rw [fineCenterParent]
  rw [hl,hr] at hQ
  let Vg:=actualOldLocalGaugeField432 g V e
  let Qg:=actualOldLocalGaugeField432 g Qbar e
  have hQ':chord Qg≤50*(K:ℝ)*δ:=hQ
  have hV:chord Vg≤δ:=hball.2 e (by simp [actualOldCoarseWeakSet432,nativeSupSelf])
  have hRel:chord (Vg*Qg⁻¹)=chord (V e*(Qbar e)⁻¹):=by
    unfold Vg Qg actualOldLocalGaugeField432
    rw [show (g e.1*V e*(g (advance e.1 e.2))⁻¹)*(g e.1*Qbar e*(g (advance e.1 e.2))⁻¹)⁻¹=
      g e.1*(V e*(Qbar e)⁻¹)*(g e.1)⁻¹ by group,chordConj]
  rw [←hRel]
  have hm:=nativeChordMul Vg Qg⁻¹
  rw [chordInv] at hm
  exact hm.trans (by nlinarith [hQ',hV])

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedPredictorNoiseDefectLocal432
