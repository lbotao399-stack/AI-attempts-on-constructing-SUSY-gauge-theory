import ActualOldNativeAllChannelSignedTaggedReadBall432
import ActualOldNativeSelectedNoiseUnaffectedSector432
import ActualOldNativeUnaffectedThreeWeakBalls432

/-! Actual signed copied noise weak chart on the original nonzero
sector. The genuine selected row and original seed partition imply
the unaffected physical center. The original W-gauge from the same
raw U / original Q / copied Ubar macro is pulled back through the
true signed affine coordinate map, including negative predecessors.
All actual pair/root and every tagged line are paid from the same
physical weak parent ball: no arbitrary weak-field callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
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

theorem actualOldNativeSelectedNoiseSignedChart432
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
    (hn:((D+6:ℕ):ℝ)≤R):
    let q:=actualOldNativeAffineSignedSite432 h e.1
    let g0:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) V
    let g:=fun x:PS N.val=>g0 (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
    let Us:=actualOldNativeAffineSignedField432 Ubar h
    let δ:=actualOldNativeOriginalWeakComparisonFinalCap432 step D K A
    (∀y,(y=e.1∨y=advance e.1 e.2)→∀i j o,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute ((T h).lift i)))
      (actualOrderedLiftRoute o ((T h).lift j-(T h).lift i)),
        chord (actualOldLocalGaugeField432 g Us f)≤δ)∧
    (∀y,(y=e.1∨y=advance e.1 e.2)→∀i o,∀f∈actualRouteReads
      (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o ((T h).lift i)),
        chord (actualOldLocalGaugeField432 g Us f)≤δ)∧
    (∀j:TagB,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute ((T h).lift (member e j))))
      (List.replicate step.L (.inl e.2)),
        chord (actualOldLocalGaugeField432 g Us f)≤δ):=by
  dsimp only
  let q:=actualOldNativeAffineSignedSite432 h e.1
  let g0:=actualOldNativeWeakRectangleGauge432 (2*D+2) (actualOldNativeWeakBallRoot432 q D) V
  let gf:=fun x:PS N.val=>g0 (physicalParent (m:=M.val) step.L x)
  have hUn:=actualOldNativeSelectedNoiseUnaffectedSector432 (hNM:=hNM)
    T V S row v U Q cut flag Sf Sn Bad r tree P hLift h e hsel χ aF aN A R
    haF haN hAF hAN hχ hSector hR
  have hBalls:=actualOldNativeUnaffectedThreeWeakBalls432 (hNM:=hNM)
    (T idH) axialDecode member decode δF δQ Cn U V a β hδQ S row v cut tag q D K R A hA
      hL2 hK hLift0 hPair0 hRoot0 hP hPC hSmall hPass hMask hUn hf hn
  obtain ⟨hPRead,hRRead,hTRead⟩:=actualOldNativeAllChannelSignedTaggedReadBall432 (hNM:=hNM)
    (T h) h e P D (hLift h) hD member
  have hg:∀f:Link N.val,actualOldNativeAffineSignedStored432 h f∈actualOldFineParentWeakSet432 (N:=N) step.L (toNativeSite q) D→
      chord (actualOldLocalGaugeField432 (gf∘actualOldNativeAffineSignedSite432 h)
        (actualOldNativeAffineSignedField432 Ubar h) f)≤actualOldNativeOriginalWeakComparisonFinalCap432 step D K A:=by
    intro f hf'
    rw [actualOldNativeAffineSignedWeakChord432]
    exact hBalls.2.1 _ hf'
  exact ⟨fun y hy i j o f hf'=>hg f (hPRead y hy i j o f hf'),
    fun y hy i o f hf'=>hg f (hRRead y hy i o f hf'),
    fun j f hf'=>hg f (hTRead j f hf')⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseSignedChart432
