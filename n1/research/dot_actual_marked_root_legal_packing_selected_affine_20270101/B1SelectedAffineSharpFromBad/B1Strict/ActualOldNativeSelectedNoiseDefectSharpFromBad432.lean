import ActualOldNativeOutputBadClearance432
import ActualOldNativeCopiedPredictorNoiseDefectSharpLocal432
import ActualOldNativeSignedNoiseRelativeChord432
import ActualOldNativeSelectedNoiseSeedClearance432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
variable {N M:ℕ+}
local instance b1NoiseSharpTCN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1NoiseSharpTCM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1NoiseSharpTCMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
    (U:Config N.val)(Q:Config M.val)(cut:ℕ)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites X step.L id Sf Sn Bad

local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1NoiseSharpTCNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
theorem actualOldNativeSelectedNoiseDefectSharpFromBad432
    (r:ℝ)(tree:Link N.val→Bool)(P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (h:H)(e:Link M.val)
    (hsel:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=true)
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (htc:0≤v.tc)
    (hPeriod:2*(2*((step.L+8*P)/step.L)+3)+2<M.val)
    (hRadius:((2*((step.L+8*P)/step.L)+5:ℕ):ℝ)+1≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (hSmall:3*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))<1)
    (hPass:3*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))<δF):
    chord (actualOldNativeAffineSignedField432 V h e*(actualOldNativeAffineSignedField432 Qbar h e)⁻¹)≤
      (6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))+
      50*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2)):=by
  let e':=actualOldNativeAffineSignedStored432 h e
  let D:=2*((step.L+8*P)/step.L)+5
  have hnear:=actualOldNativeSignedNoiseStoredTailNear432 h e
  have hFar:∀s:actualChosenSeeds Sf Sn Bad,∀y∈sites s,(D:ℝ)<dist (toNativeSite e'.1) y:=by
    intro s y hy
    have hf:=actualOldNativeSelectedNoiseAnchorFar432 (hNM:=hNM) sites r tree T V P hLift h e hsel s y hy
    have ht:=dist_triangle (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) (toNativeSite e'.1) y
    change dist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) (toNativeSite e'.1)≤1 at hnear
    change (D:ℝ)+1≤_ at hRadius
    linarith
  rw [actualOldNativeSignedNoiseRelativeChord432]
  have hdef:=actualOldNativeCopiedPredictorNoiseDefectSharpLocal432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn hδQ
    V a b e' P (hLift idH) v.tc htc hPeriod (by simpa only [mul_assoc] using hSmall) (by simpa only [mul_assoc] using hPass)
      (fun x hx=>actualOldNativeOutputBadCoarseBall432 S step row v U Ubar V Q cut Sf Sn Bad hBad
        (toNativeSite e'.1) D htc hFar x (by
          change (nativeSupDist (toNativeSite e'.1) (toNativeSite x):ℝ)≤(D:ℝ)
          exact_mod_cast hx))
  exact hdef.trans_eq (by ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseDefectSharpFromBad432
