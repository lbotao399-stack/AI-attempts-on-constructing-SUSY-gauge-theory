import ActualOldNativeCanonicalRawBareMarkedGaussianIntegral432
import ActualOldNativeHeldComplexTiltedRatioProduct432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedAffineMask851 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851 XuGap.NativeSchwartz XuGap.ActualInnerOwnerRefinement851
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851 XuGap.ActualRowColQuadratic851
open scoped BigOperators Matrix
noncomputable section
local instance rootComplexb1ActualGaussGuard2(p:Prop):Decidable p:=Classical.propDecidable p
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance rootComplexb1OwnerHeldN34W942BareCoreThin3 : NeZero N.val:=⟨N.ne_zero⟩
local instance rootComplexb1OwnerHeldM34W942BareCoreThin3 : NeZero M.val:=⟨M.ne_zero⟩
local instance rootComplexb1OwnerHeldMetric34W942BareCoreThin3 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance rootComplexb1OwnerHeldNonempty34W942BareCoreThin3 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance rootComplexb1BareHeldActiveThin3:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (y:ℝ)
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
local notation "Jact"=>NativeActiveLinkSlot432 N M step.L sites0 r tree
local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree
local notation "curryAct"=>actualOldNativeActiveColorCurry432 N M step.L sites0 r tree
local notation "bare"=>actualOldNativeCanonicalRawBareSource432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
  steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport
/-- Original raw marked active Haar source in the complete signed ratio
product, with the exact original Gaussian/complex partition ratio. The
same fixed covariance, selected energy, field, chart and Haar sinc
factors are retained. -/
theorem actualOldNativeCanonicalRawBareMarkedComplexRatioIntegral432
    (hC:((Win).cov A0).PosDef)(hy:0<y)(ha:0<cchart*v.t)
    (hsmall:2*(cchart*v.t)<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (βc:ℂ)(hβ:0<βc.re)(Obs:Config N.val→ℂ)(hF:StronglyMeasurable (fun U=>bare U βc*Obs U))
    (O:NativeWindowRoster (Link N.val×Fin 3))
    (hG:(fullSelectedGram Win A0).PosDef)
    (hS:(actualSymCovariance (fullSelectedGram Win A0) O).PosDef)
    (hO:∀i:Iact,O.patch ((Win).loc i)=(Win).patch i)
    (e:Iact≃(Win).active)(he:∀i:Iact,(e i).val=(Win).loc i)
    (δr B:ℝ)(hδ:0≤δr)(hδ1:δr<1)(hB:0≤B)
    (hE:rowCap (fullSelectedGram Win A0*actualSymCovariance (fullSelectedGram Win A0) O-1) δr)
    (hA:rowCap (fullSelectedGram Win A0) B):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let C:=(Win).cov A0
    let Q:=C⁻¹
    let n:=(actualOldNativeActiveLinks432 N M step.L sites0 r tree).card
    let ww:=fun z:Iact→ℝ=>curryAct ((Win).mean A0+g•z)
    let Uheld:=actualHeldNativeField Win A0 g Ubar UF (actualFrozenLink sites0 step.L r tree)
    let F:=fun z:Iact→ℝ=> (if ww z∈Set.univ.pi (fun _:Jact=>lieOpenBall) then
          (∏e:Jact,actualOldNativeOwnerHaarSincRatio432 (actualOldNativePauliRadius432 (ww z e))) • (bare (Uheld z) βc*Obs (Uheld z)) else 0)
    let b:=βc*(g:ℂ)^2
    let GG:=fullSelectedGram Win A0
    let j:=fullSelectedSource Win A0
    let q:=originalRealQuadratic944 Q
    let d:=fun z:Iact→ℝ=>actualOldNativeSelectedAffineEnergy432 Win A0 (actualHeldCoordinate Win A0 g z)-
      actualOldNativeSelectedAffineEnergy432 Win A0 (actualHeldCoordinate Win A0 0 (fun _=>0))
    (∫ Uact:Jact→SU2,bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Uact) βc*
        Obs (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Uact)
      ∂Measure.pi (fun _:Jact=>XuGap.ActualSU2HaarU01.haar))=
    (actualOldNativeHaarGaussianConstant432 y^n*Real.sqrt C.det) •
      ((originalComplexPartition944 Q b/(originalGaussianPartition944 Q:ℂ))*
        (∫z,(∏'l:RatioLabel (Link N.val×Fin 3) Iact,(1+(Complex.exp (ratioExponent GG O j βc g (Win).loc z l)-1)))*
          (Complex.exp (βc*(d z:ℂ))*F z)*
          (Complex.exp (-b*(q z:ℂ)/2)/originalComplexPartition944 Q b))):=by
  classical
  intro g C Q n ww Uheld F b GG j q d
  have hhaar:=actualOldNativeCanonicalRawBareMarkedGaussianIntegral432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen
    y χ rho δ Wth cchart selectedK Xsupport hC hy ha hsmall hχ βc Obs hF
  have htilt:=actualOldNativeHeldComplexTiltedRatioProduct432 Win A0 O hG hS hC hO e he y hy βc hβ
    δr B hδ hδ1 hB hE hA F
  exact hhaar.trans (congrArg (fun x:ℂ=>(actualOldNativeHaarGaussianConstant432 y^n*Real.sqrt C.det) • x) htilt)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareMarkedComplexRatioIntegral432
