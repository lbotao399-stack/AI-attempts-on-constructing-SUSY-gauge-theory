import ActualOldNativeSelectedNoiseSignedChart432
import ActualOldNativeAllChannelSelectedWeakPaths432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {N M:ℕ+}
local instance b1SectorN15 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1SectorM15 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1SectorMetric15 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1SectorNonempty15 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(U:Config N.val)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Q"=>rawPredictor432 G U a β hδQ
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites"=>generatedSeedSites X step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag

variable (r:ℝ)
local notation "Col"=>ActualOldDirectCol432 N
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "Us" h:arg =>actualOldNativeAffineSignedField432 Ubar h
local notation "Gh" h:arg =>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Dh" h:arg e:arg =>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e

theorem actualOldNativeAllChannelSelectedWeakFromSector432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (χ:ℝ→ℝ)(aF aN A R:ℝ)(haF:0<aF)(haN:0<aN)(hAF:2*aF≤A)(hAN:2*aN≤A)(hA:0≤A)
    (hχ:∀z,4≤z→χ z=0)
    (hSector:actualOldNativeOriginalSectorProduct432 S step row v U Ubar V Q cut Sf Sn χ aF aN≠0)
    (hR:R≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (D K:ℕ)(hD:((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2≤(D:ℝ))
    (hL2:2≤step.L)(hK:4*step.L≤K)
    (hLift0:∀i:I,(canonicalRoute ((T idH).lift i)).length≤K)
    (hPair0:∀i j o,(actualOrderedLiftRoute o ((T idH).lift j-(T idH).lift i)).length≤K)
    (hRoot0:∀i o,(actualOrderedLiftRoute o ((T idH).lift i)).length≤K)
    (hP:2*(2*step.L+2*K+2)+2<N.val)(hPC:2*D+2<M.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (hMask:∀f,tree f=true→U f=1)
    (hf:((D+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤R)
    (hn:((D+6:ℕ):ℝ)≤R)
    (ε:ℝ)(hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)
    (haFit:actualOldNativeOriginalWeakComparisonFinalCap432 step D K A≤Classical.choose
      (actualOldNativeAllChannelCopiedWeakGaugeUniform432 (step:=step) (I:=I) P ε δF δQ hε hF hFs hQ hδQ))
    (hMem:∀h e,sb h e=true→∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d):
    (∀h e,sb h e=true→ rawSiteOK432 (Gh h) (Us h) e.1∧
      rawSiteOK432 (Gh h) (Us h) (advance e.1 e.2)∧rawBondOK432 (Gh h) (Us h) a e)∧
    (∀h e,sb h e=true→∀q:Col,∃g:PS N.val→SU2,
      ∑d:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g (Us h))
        (actualOldProtectedRecordGauge432 N g (Dh h e)) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d-
        actualFirstRecordRootedBondLinear432 (Dh h e)
          (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,d)))^2≤ε^2):=by
  let α:=actualOldNativeOriginalWeakComparisonFinalCap432 step D K A
  let g:=fun h (e:Link M.val) (x:PS N.val)=>
    actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 (actualOldNativeAffineSignedSite432 h e.1) D) V
      (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
  have hα:0≤α:=by unfold α actualOldNativeOriginalWeakComparisonFinalCap432 actualOldNativeOriginalWeakComparisonDelta432 actualOldNativeOriginalWeakComparisonQCap432 actualOldNativeRawFineComparisonChordCap432; positivity
  let hpaths:=fun h e hs=>actualOldNativeSelectedNoiseSignedChart432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn U a β hδQ
    S row v cut flag Sf Sn Bad tag r P hLift h e hs χ aF aN A R haF haN hAF hAN hA hχ hSector hR
    D K hD hL2 hK hLift0 hPair0 hRoot0 hP hPC hSmall hPass hMask hf hn
  exact actualOldNativeAllChannelSelectedWeakPaths432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    sites r tag P hLift ε hε hF hFs hQ g α hα haFit hMem
    (fun h e hs=>(hpaths h e hs).1) (fun h e hs=>(hpaths h e hs).2.1) (fun h e hs=>(hpaths h e hs).2.2)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelSelectedWeakFromSector432
