import ActualOldNativeSelectedNoiseSignedChart432
import ActualOldNativeAllChannelCopiedWeakGaugeUniform432

/-! Actual signed copied noise weak chart on the original nonzero
sector. The genuine selected row and original seed partition imply
the unaffected physical center. The original W-gauge from the same
raw U / original Q / copied Ubar macro is pulled back through the
true signed affine coordinate map, including negative predecessors.
All actual pair/root and every tagged line are paid from the same
physical weak parent ball: no arbitrary weak-field callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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

theorem actualOldNativeSelectedNoiseWeakDQFromSector432
    (r:ℝ)(P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (h:H)(e:Link M.val)(hsel:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=true)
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
    (hα:actualOldNativeOriginalWeakComparisonFinalCap432 step D K A≤
      Classical.choose (actualOldNativeAllChannelCopiedWeakGaugeUniform432 (step:=step) (I:=I)
        P ε δF δQ hε hF hFs hQ hδQ))
    (hMem:∀d,member e (decode e d)=(T h).member d)
    (qcol:ActualOldDirectCol432 N):
    let Us:=actualOldNativeAffineSignedField432 Ubar h
    let Drec:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
    (let Gh:=actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn;
      rawSiteOK432 Gh Us e.1∧rawSiteOK432 Gh Us (advance e.1 e.2)∧rawBondOK432 Gh Us a e)∧
    (∃g:PS N.val→SU2,
      (∀c:Fin 3,actualOldDirectReferenceDQValue432 N Us Drec c qcol=
        ∑d:Fin 3,adjColor ((g Drec.rootL)⁻¹) c d*
          actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Us)
            (actualOldProtectedRecordGauge432 N g Drec)
            (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N qcol)) d)∧
      ∑c:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Us)
        (actualOldProtectedRecordGauge432 N g Drec) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N qcol)) c-
        actualFirstRecordRootedBondLinear432 Drec (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N qcol) (f,c)))^2≤ε^2):=by
  let q:=actualOldNativeAffineSignedSite432 h e.1
  let g0:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) V
  let g:=fun x:PS N.val=>g0 (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
  let δ:=actualOldNativeOriginalWeakComparisonFinalCap432 step D K A
  have hδ:0≤δ:=by
    dsimp [δ,actualOldNativeOriginalWeakComparisonFinalCap432,actualOldNativeOriginalWeakComparisonDelta432,
      actualOldNativeOriginalWeakComparisonQCap432,actualOldNativeRawFineComparisonChordCap432]
    positivity
  have hpaths:=actualOldNativeSelectedNoiseSignedChart432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn U a β hδQ
    S row v cut flag Sf Sn Bad tag r P hLift h e hsel χ aF aN A R haF haN hAF hAN hA hχ hSector hR D K hD
      hL2 hK hLift0 hPair0 hRoot0 hP hPC hSmall hPass hMask hf hn
  have hProp:=(Classical.choose_spec (actualOldNativeAllChannelCopiedWeakGaugeUniform432 (step:=step) (I:=I)
      P ε δF δQ hε hF hFs hQ hδQ)).2
  have hResult:=hProp N M hNM T h TagA TagB axialDecode member decode Cn V qcol g a β e δ
    hδ hα hMem (hLift h) hpaths.1 hpaths.2.1 hpaths.2.2
  exact ⟨hResult.1,g,hResult.2⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseWeakDQFromSector432
