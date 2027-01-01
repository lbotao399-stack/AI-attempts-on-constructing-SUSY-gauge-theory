import ActualOldNativeCanonicalRawBareCore432
import ActualOldNativeRawBroadChartIntegralReceiver432
import ActualOldNativeActiveHeldHaarGaussianIntegral432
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
open scoped BigOperators Matrix
noncomputable section
local instance b1ActualGaussGuard2(p:Prop):Decidable p:=Classical.propDecidable p
set_option maxHeartbeats 3000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}
local instance b1OwnerHeldN34W942BareCoreThin3 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreThin3 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreThin3 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreThin3 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1BareHeldActiveThin3:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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
/-- Actual ORIGINAL weighted marked active raw source integral with
an explicit observable Obs of the same physical raw field, restricted
to the positive chart by its own literal broad profiles, not a
support callback. Reparameterized with the exact same fixed original
covariance Gaussian. Bare source contains no det/frozen/selected
affine normalization and receives exactly one Haar ratio from the
chart. hF is measurability of the displayed actual source, not a
surrogate integrand. No physical marked observable registration is
claimed by this receiver. -/
theorem actualOldNativeCanonicalRawBareMarkedGaussianIntegral432
    (hC:((Win).cov A0).PosDef)(hy:0<y)(ha:0<cchart*v.t)
    (hsmall:2*(cchart*v.t)<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (βc:ℂ)(Obs:Config N.val→ℂ)(hF:StronglyMeasurable (fun U=>bare U βc*Obs U)):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let C:=(Win).cov A0
    let Q:=C⁻¹
    let n:=(actualOldNativeActiveLinks432 N M step.L sites0 r tree).card
    let q:Jact→SU2:=fun e=>Ubar e.val
    let ww:=fun z:Iact→ℝ=>curryAct ((Win).mean A0+g•z)
    let Uheld:=actualHeldNativeField Win A0 g Ubar UF (actualFrozenLink sites0 step.L r tree)
    (∫ Uact:Jact→SU2,bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Uact) βc*
        Obs (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Uact)
      ∂Measure.pi (fun _:Jact=>XuGap.ActualSU2HaarU01.haar))=
    (actualOldNativeHaarGaussianConstant432 y^n*Real.sqrt C.det) •
      (∫ z,Real.exp (originalRealQuadratic944 Q z/2) •
        (if ww z∈Set.univ.pi (fun _:Jact=>lieOpenBall) then
          (∏e:Jact,actualOldNativeOwnerHaarSincRatio432 (actualOldNativePauliRadius432 (ww z e))) • (bare (Uheld z) βc*Obs (Uheld z))
         else 0) ∂originalGaussianMeasure944 Q):=by
  classical
  let q:Jact→SU2:=fun e=>Ubar e.val
  let F:=fun U:Config N.val=>bare U βc*Obs U
  let Fc:=fun Uact:Jact→SU2=>F (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Uact)
  have hSup:∀U:Jact→SU2,Fc U≠0→∀e:Jact,smallProfile χ (cchart*v.t) (angle (U e*(q e)⁻¹))≠0:=by
    intro U hU e
    have he:active e.val=true:=(Finset.mem_filter.mp e.property).2
    have hc:actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF U e.val=U e:=by
      unfold actualOldNativeActiveLinkCompletion432
      rw [dif_pos e.property]
    have hBare:bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF U) βc≠0:=by
      intro hz
      apply hU
      change bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF U) βc*_ =0
      rw [hz,zero_mul]
    have h:=actualOldNativeCanonicalRawBareSupport432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
       steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport
       (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF U) βc hBare e.val he
    change smallProfile χ (cchart*v.t) (angle (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF U e.val*(Ubar e.val)⁻¹))≠0 at h
    rw [hc] at h
    exact h
  have hres:=actualOldNativeRawBroadChartIntegralReceiver432 q χ (cchart*v.t) ha hsmall hχ Fc hSup
  exact hres.trans (actualOldNativeActiveHeldHaarGaussianIntegral432 N M step.L sites0 r tree Ubar UF A0 hC F hF y hy)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareMarkedGaussianIntegral432
