import ActualOldNativeCanonicalRawBareCore432
import ActualOldNativeActiveHeldChartSurjective432
import ActualOldNativeCompactLogHaarChart432
import ActualOldNativeHeldTreeOneUnified432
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
local instance b1OwnerHeldN34W942BareCoreThin0 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1OwnerHeldM34W942BareCoreThin0 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1OwnerHeldMetric34W942BareCoreThin0 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1OwnerHeldNonempty34W942BareCoreThin0 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1BareHeldActiveThin0:DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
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

/-- A real nonzero raw bare source at an active physical point gives
a literal held chart witness for the SAME original sector. This is
before any covariance PosDef or Gaussian probability argument. -/
theorem actualOldNativeCanonicalRawBareHeldWitness432
    (hy:0<y)(ha:0<cchart*v.t)(hsmall:2*(cchart*v.t)<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)
    (βc:ℂ)(Ua:Jact→SU2)
    (hB:bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Ua) βc≠0):
    ∃z:Iact→ℝ,let Uheld:=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z
      Uheld=actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Ua ∧
      actualOldNativeOriginalSectorProduct432 S step row v Uheld Ubar V (rawPredictor432 G Uheld a β hδQ)
        cut Sf Sn χ (δ*v.t) (Wth*v.t)≠0:=by
  classical
  let U:=actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Ua
  have hChart:Ua∈actualOldNativeRelativeProductHemisphere432 (fun e:Jact=>Ubar e.val):=by
    intro e _
    have he:active e.val=true:=(Finset.mem_filter.mp e.property).2
    have hc:U e.val=Ua e:=by
      unfold U actualOldNativeActiveLinkCompletion432
      rw [dif_pos e.property]
    have h:=actualOldNativeCanonicalRawBareSupport432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
       steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc hB e.val he
    change smallProfile χ (cchart*v.t) (angle (U e.val*(Ubar e.val)⁻¹))≠0 at h
    rw [hc] at h
    exact (actualOldNativeRawBroadChartRelativeHemisphere432 (Ubar e.val) (Ua e) χ (cchart*v.t) ha hsmall hχ h).1
  have hG:(Real.sqrt y)⁻¹≠0:=by positivity
  obtain ⟨zz,hz,_⟩:=actualOldNativeActiveHeldChartSurjective432 N M step.L sites0 r tree A0
    (Real.sqrt y)⁻¹ Ubar UF hG Ua hChart
  refine ⟨zz,hz,?_⟩
  change actualOldNativeOriginalSectorProduct432 S step row v
    (actualHeldNativeField Win A0 (Real.sqrt y)⁻¹ Ubar UF (actualFrozenLink sites0 step.L r tree) zz)
    Ubar V (rawPredictor432 G
      (actualHeldNativeField Win A0 (Real.sqrt y)⁻¹ Ubar UF (actualFrozenLink sites0 step.L r tree) zz) a β hδQ)
      cut Sf Sn χ (δ*v.t) (Wth*v.t)≠0
  rw [hz]
  exact actualOldNativeCanonicalRawBareSectorNonzero432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    steps row v cut Sf Sn sites0 tag r χ rho δ Wth cchart selectedK Xsupport U βc hB

/-- A bare source either has a true raw witness and therefore a
literal held-sector witness, or is identically zero before any
covariance is formed. -/
theorem actualOldNativeCanonicalRawBareWitnessDichotomy432
    (hy:0<y)(ha:0<cchart*v.t)(hsmall:2*(cchart*v.t)<Real.pi/2)(hχ:∀s:ℝ,4≤s→χ s=0)(βc:ℂ):
    (∃z:Iact→ℝ,let Uheld:=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z
      actualOldNativeOriginalSectorProduct432 S step row v Uheld Ubar V (rawPredictor432 G Uheld a β hδQ)
        cut Sf Sn χ (δ*v.t) (Wth*v.t)≠0)∨
    (∀Ua:Jact→SU2,bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Ua) βc=0):=by
  classical
  by_cases h:∃Ua:Jact→SU2,bare (actualOldNativeActiveLinkCompletion432 N M step.L sites0 r tree Ubar UF Ua) βc≠0
  · obtain ⟨Ua,hUa⟩:=h
    obtain ⟨zz,_,hSector⟩:=actualOldNativeCanonicalRawBareHeldWitness432 (hNM:=hNM) T V axialDecode member decode
      δF δQ Cn a β hδQ steps row v cut Sf Sn sites0 tag r UF dchart cfrozen χfrozen y χ rho δ Wth cchart
      selectedK Xsupport hy ha hsmall hχ βc Ua hUa
    exact Or.inl ⟨zz,hSector⟩
  · exact Or.inr (fun Ua=>not_not.mp (fun hUa=>h ⟨Ua,hUa⟩))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareHeldWitness432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalRawBareWitnessDichotomy432
