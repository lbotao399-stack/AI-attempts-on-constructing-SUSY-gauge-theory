import ActualOldNativeTreeRelativeFinePlaquettesComplete432
import ActualOldNativeActiveCenterUnaffectedSector432
import ActualOldNativeUnaffectedComparisonBallCaps432
import ActualOldCompactGivenMinSameRaw432

/-! Literal original active tree-slice broad chart cutoff equals one.
Original nonzero fine/noise sector -> actual generated seed clearance
-> true local fine plaquette/noise caps -> original raw Q relative
tree estimate (10.6). No broad cutoff support hypothesis is used. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualChosenSeedSector851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option maxRecDepth 4096
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance rootBroadN432:NeZero N.val:=⟨N.ne_zero⟩
local instance rootBroadM432:NeZero M.val:=⟨M.ne_zero⟩
local instance rootBroadMetric432:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB Flag:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA]
  [Fintype TagB][Nonempty TagB][Fintype Flag][DecidableEq Flag]
local instance rootBroadNonempty432:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(V:Config M.val)(a:PS M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (U:Config N.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Q"=>rawPredictor432 G U a b hδQ
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites0"=>generatedSeedSites X step.L flag Sf Sn Bad
variable (r:ℝ)(tag:PS M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (i:ActualOldOrdinaryNativeCol432 N)
local notation "q"=>physicalParent (m:=M.val) step.L i.1.1
variable (K:ℕ)(A:ℝ)
local notation "D"=>2*step.L+2*K+2
local notation "δ"=>6*A*(2*((D:ℕ):ℝ)+2)

theorem actualOldNativeRawActiveBroadChord432
    (aF:ℝ)(haF:0<aF) (aN:ℝ)(haN:0<aN)(χ:ℝ→ℝ)
    (hAF:2*aF≤A)(hAN:2*aN≤A)(hχ:∀z,4≤z→χ z=0)
    (hActive:i∈(actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree).active)
    (hSector:actualOldNativeOriginalSectorProduct432 S step row v U Ubar V Q cut Sf Sn χ aF aN≠0)
    (hMask:∀f,tree f=true→U f=1)
    (hK:4*step.L≤K)(hL2:2≤step.L)(hPeriod:2*D+2<N.val)
    (hSmall:3*(K:ℝ)*δ<1)(hPass:3*(K:ℝ)*δ<δF)
    (hLift:∀u:I,(canonicalRoute ((T idH).lift u)).length≤K)
    (hPair:∀u w o,(actualOrderedLiftRoute o ((T idH).lift w-(T idH).lift u)).length≤K)
    (hRoot:∀u o,(actualOrderedLiftRoute o ((T idH).lift u)).length≤K)
    (hFineRadius:((3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤10*r)
    (hNoiseRadius:(6:ℝ)≤10*r):
    chord (U i.1*(Ubar i.1)⁻¹)≤(8*(step.L:ℝ)+1)*δ+50*(K:ℝ)*δ+A:=by
  have hA:0≤A:=by linarith
  have hUnaffected:actualOldNativeUnaffectedAnchor432 S step row v U Ubar V Q cut q (10*r) A:=
    actualOldNativeActiveCenterUnaffectedSector432 (N:=N) (M:=M) (step:=step) V S row v U Q cut
      flag Sf Sn Bad r tree i hActive χ aF aN A (10*r) haF haN hAF hAN hχ hSector (le_refl _)
  obtain ⟨hF,hN⟩:=actualOldNativeUnaffectedComparisonBallCaps432 S step row v U Ubar V Q cut
    hNM q (10*r) A hA 0 K hUnaffected hFineRadius (by simpa using hNoiseRadius)
  have hq:nativeSupDist (toNativeSite q) (toNativeSite q)≤0+2:=by simp [nativeSupSelf]
  have hno:nativeSupDist (toNativeSite q) (toNativeSite q)≤0+6:=by simp [nativeSupSelf]
  exact actualOldNativeTreeRelativeFromFinePlaquettes432 (hNM:=hNM) (T idH) axialDecode member decode
    δF δQ Cn hδQ U V tag a b i.1 K A A hA hA hK hL2 hPeriod hSmall hPass
    (actualOldNativeRawLocalTreeMaskReadsOne432 step.L step.hL hNM tag U hMask)
    (hF q hq) hLift hPair hRoot (fun _=>hN (q,i.1.2) hno)

theorem actualOldNativeRawBroadAngleOne432 (u:SU2)(χ:ℝ→ℝ)(C c:ℝ)
    (hc:0<c)(hChart:(Real.pi/2)*C≤c)(hChord:chord u≤C)
    (hχone:∀x≤1,χ x=1):
    χ ((angle u/c)^2)=1:=by
  have hAng:angle u≤c:=
    ((actualOldCompactAngleLeChord432 u).trans (mul_le_mul_of_nonneg_left hChord (by positivity))).trans hChart
  have h0:0≤angle u/c:=div_nonneg (Real.arccos_nonneg _) hc.le
  have h1:angle u/c≤1:=(div_le_one hc).mpr hAng
  exact hχone _ (by nlinarith)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawActiveBroadChord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBroadAngleOne432
