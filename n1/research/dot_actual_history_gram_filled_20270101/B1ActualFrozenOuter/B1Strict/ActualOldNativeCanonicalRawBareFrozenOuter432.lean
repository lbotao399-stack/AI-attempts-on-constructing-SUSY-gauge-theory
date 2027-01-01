import ActualOldNativeCanonicalRawBareTreeLift432
import ActualOldNativeCanonicalRawBareIntegrable432
import ActualOldNativeActualFreeActiveFrozenHaar432
import ActualOldNativeCanonicalRawBareCore432
import ActualOldNativeAllChannelTreeRawActionGauge432
import ActualOldNativeRawReverseLikelihoodKeyLaw432
import ActualOldNativeRawLocalTreeGaugeIntegral432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34W942BareCoreThin7 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreThin7 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreThin7 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreThin7 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Seed:Type}[Fintype Seed]
variable (sites0:Seed→Finset (NativeSite M.val))(tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "w"=>fun (_:H)=>(1/384:ℝ)
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)
variable {Klabel:Type}(selectedK:Finset Klabel)(Xsupport:Klabel→Finset (PS N.val))
local notation "covered"=>actualOldNativeInputCovered432 selectedK Xsupport
local notation "active"=>actualActiveLink sites0 step.L r tree
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "LIK"=>ActualOldNativeReverseLikelihoodKey432 M.val
local notation "Xraw"=> (fun U:Config N.val=>registeredOrdinaryInput S step row v U Ubar V (rawPredictor432 G U a β hδQ) cut)
local notation "Draw"=> (fun U:Config N.val=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut U)
local notation "angleRaw"=> (fun U:Config N.val=>fun e:Link N.val=>angle (U e*(Ubar e)⁻¹))
local notation "preprofileRaw"=> (fun U:Config N.val=>actualOldNativeOwnerPreHaarProfileValue432 (Xraw U) χ rho δ Wth cchart Sf Sn covered
  (actualOldNativeFineBad432 U v.t) active (angleRaw U))
local notation "bare"=>actualOldNativeCanonicalRawBareSource432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport
open B7ActualOldRelativeGaugeFiber
local notation "Jact"=>NativeActiveLinkSlot432 N M step.L sites0 r tree
local notation "Jfro"=>NativeFrozenLinkSlot432 step hNM tag sites0 r
local instance b1FrozenOuterFroFin : Fintype Jfro:=Fintype.ofFinite _
local notation "complete"=>fun p:(Jact→SU2)×(Jfro→SU2)=>
  actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar
    (actualOldNativeFrozenFill432 step hNM tag sites0 r p.2) p.1

theorem actualOldNativeCanonicalActiveFrozenCompleteBorel432:
    Measurable complete:=by
  classical
  apply measurable_pi_iff.mpr
  intro e
  unfold actualOldNativeActiveLinkCompletion432
  by_cases ha:e∈actualOldNativeActiveLinks432 N M step.L sites0 r tree
  · simp only [dif_pos ha]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [dif_neg ha]
    by_cases hf:actualFrozenLink sites0 step.L r tree e=true
    · simp only [if_pos hf,actualOldNativeFrozenFill432]
      have hf':e∈actualOldNativeFrozenLinks432 N M step.L sites0 r tree:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩
      simp only [dif_pos hf']
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [if_neg hf]
      exact measurable_const

/-- Original fixed-tag, fixed-sector physical raw Haar integral,
with literal coordinate-profile tree lift. True free Haar split and
actual boundedness justify frozen-outer/active-inner Fubini. No
interacting independence and no positive covariance inference. -/
theorem actualOldNativeCanonicalRawBareFrozenOuter432(βc:ℂ)
    (hPeriod:1<M.val)(hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hχ:Measurable χ)(hρ:Measurable rho)
    (hχb:∀t,0≤χ t∧χ t≤1)(hρb:∀t,0≤rho t∧rho t≤1):
    (∫U,actualOldNativeCanonicalRawBareTreeLift432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
      steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc∂linkMeasure N.val)=
    ∫Uf:Jfro→SU2,∫Ua:Jact→SU2,bare (complete (Ua,Uf)) βc
      ∂Measure.pi (fun _:Jact=>gaugeHaar) ∂Measure.pi (fun _:Jfro=>gaugeHaar):=by
  have hb:=actualOldNativeCanonicalRawBareUniformBorel432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hF hFsmall hχ hρ βc
  have hbounded:=actualOldNativeCanonicalRawBareBound432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hχb hρb βc
  have hMeas:=actualOldNativeCanonicalActiveFrozenCompleteBorel432 (hNM:=hNM) (V:=V) (sites0:=sites0) (tag:=tag) (r:=r)
  have hint:Integrable (fun p:(Jact→SU2)×(Jfro→SU2)=>bare (complete p) βc)
      ((Measure.pi (fun _:Jact=>gaugeHaar)).prod (Measure.pi (fun _:Jfro=>gaugeHaar))) :=
    actualFiniteBoundedIntegrable432 _ _ (hb.comp_measurable hMeas)
      (actualFiniteBoundedComp432 _ complete hbounded)
  rw [actualOldNativeCanonicalRawBareTreeLiftIntegral432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport βc hF hFsmall hb]
  exact actualOldNativeFreeFrozenOuterIntegral432 step hNM tag sites0 r hPeriod V
    (fun U=>bare U βc) hint
theorem actualOldNativeCanonicalRawBareFrozenInnerIntegrable432(βc:ℂ)
    (hPeriod:1<M.val)(hF:0≤δF)(hFsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hχ:Measurable χ)(hρ:Measurable rho)
    (hχb:∀t,0≤χ t∧χ t≤1)(hρb:∀t,0≤rho t∧rho t≤1):
    Integrable (fun Uf:Jfro→SU2=>∫Ua:Jact→SU2,bare (complete (Ua,Uf)) βc
      ∂Measure.pi (fun _:Jact=>gaugeHaar)) (Measure.pi (fun _:Jfro=>gaugeHaar)):=by
  have hb:=actualOldNativeCanonicalRawBareUniformBorel432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hF hFsmall hχ hρ βc
  have hbounded:=actualOldNativeCanonicalRawBareBound432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a β hδQ steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport hχb hρb βc
  have hMeas:=actualOldNativeCanonicalActiveFrozenCompleteBorel432 (hNM:=hNM) (V:=V) (sites0:=sites0) (tag:=tag) (r:=r)
  have hint:Integrable (fun p:(Jact→SU2)×(Jfro→SU2)=>bare (complete p) βc)
      ((Measure.pi (fun _:Jact=>gaugeHaar)).prod (Measure.pi (fun _:Jfro=>gaugeHaar))) :=
    actualFiniteBoundedIntegrable432 _ _ (hb.comp_measurable hMeas)
      (actualFiniteBoundedComp432 _ complete hbounded)
  exact hint.integral_prod_right

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareFrozenOuter432

#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareFrozenInnerIntegrable432
