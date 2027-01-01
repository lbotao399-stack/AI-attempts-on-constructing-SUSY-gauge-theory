import ActualOldNativeAllChannelSelectedWeakFromSector432
import ActualOldNativeAllChannelCanonicalCovarianceFromBothBalls432
import ActualOldNativeAllChannelCanonicalFloorFromOriginalSector432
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
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualPrincipalPathPower851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000
variable {N M:ℕ+}
local instance b1SectorN16 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1SectorM16 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1SectorMetric16 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1SectorNonempty16 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(U:Config N.val)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Q"=>rawPredictor432 G U a β hδQ
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites"=>generatedSeedSites X step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag

variable (r:ℝ)
local notation "Col"=>ActualOldDirectCol432 N
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree
local notation "Us" h:arg =>actualOldNativeAffineSignedField432 Ubar h
local notation "Gh" h:arg =>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Dh" h:arg e:arg =>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e

variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "AA"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "GG"=>fullSelectedGram Win AA
local instance b1SectorActive16 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
theorem actualOldNativeAllChannelCanonicalWeightedFloorFromSector432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (χ:ℝ→ℝ)(aF aN A R:ℝ)(haF:0<aF)(haN:0<aN)(hAF:2*aF≤A)(hAN:2*aN≤A)(hA:0≤A)
    (hχ:∀z,4≤z→χ z=0)
    (hSector:actualOldNativeOriginalSectorProduct432 S step row v U Ubar V Q cut Sf Sn χ aF aN≠0)
    (hR:R≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (D K:ℕ)(hD:((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2≤(D:ℝ))
    (hL2:2≤step.L)(hK:4*step.L≤K)
    (hK0:step.L+8*P≤K)
    (hP:2*(2*step.L+2*K+2)+2<N.val)(hPC:2*D+2<M.val)
    (hSmall:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1)
    (hPass:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF)
    (hMask:∀f,tree f=true→U f=1)
    (hf:((D+3+(2*step.L+2*K+4)/step.L:ℕ):ℝ)≤R)
    (hn:((D+6:ℕ):ℝ)≤R)
    (ε:ℝ)(hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)
    (haFit:actualOldNativeOriginalWeakComparisonFinalCap432 step D K A≤Classical.choose
      (actualOldNativeAllChannelCopiedWeakGaugeUniform432 (step:=step) (I:=I) P ε δF δQ hε hF hFs hQ hδQ))
    (hMem:∀h e,sb h e=true→∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (J:ℕ)(hHist:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκhist:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (lam ρ:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hLower:A<Classical.choose (actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
      (step:=step) (I:=I) row P δF δQ hcd hκ hL2 hF hFs hQ hδQ))
    (hFloorPeriod:2*(5*step.L+12*P)+1<N.val)
    (hCoarsePeriod:2*(60*(5*step.L+12*P)+20)+2<M.val)
    (hFinePeriod:2*(2*step.L+2*(step.L+8*P)+2)+2<N.val)
    (hFloorRadius:((60*(5*step.L+12*P)+20+3+(2*step.L+2*(step.L+8*P)+4)/step.L:ℕ):ℝ)≤10*r)
    (hFloorRadius2:((60*(5*step.L+12*P)+20+6:ℕ):ℝ)≤10*r)
    (hMem0:∀e d,member e (decode e d)=(T idH).member d):
    let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
    let RF:=(4:ℝ)/(step.L:ℝ)+2
    let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
    let F0:=12*Real.exp (lam*RF)
    let N0:=3*BQ*Real.exp (lam*RQ)
    let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
    let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
    let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
    let Bw:ℝ:=B^2+1
    let d:=actualOldNativeColumnDist432 N M step.L
    0≤B∧
      (∀i:Row,∑q:Col,|(AA).L i q| * Real.exp (ρ*dist (actualOldNativeAllChannelRowAnchor432 N M step.L i)
        (actualOldNativePhysicalColumnAnchor432 N M step.L q))≤B)∧
      (∀q:Col,∑i:Row,|(AA).L i q| * Real.exp (ρ*dist (actualOldNativeAllChannelRowAnchor432 N M step.L i)
        (actualOldNativePhysicalColumnAnchor432 N M step.L q))≤B)∧
    (GG-m•(1:Matrix Col Col ℝ)).PosSemidef∧
      (∀i,∑j,weightAbs d ρ GG i j≤Bw)∧
      (∀j,∑i,weightAbs d ρ GG i j≤Bw):=by
  let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
  let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
  let RF:=(4:ℝ)/(step.L:ℝ)+2
  let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
  let F0:=12*Real.exp (lam*RF)
  let N0:=3*BQ*Real.exp (lam*RQ)
  let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
  let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
  let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
  let Bw:ℝ:=B^2+1
  have hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).1
  have hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).2.1
  have hB:0≤Bw:=by dsimp [Bw];positivity
  obtain ⟨_,hPair0',hRoot0'⟩:=actualOldNativeSharedLiftWeakPathCap432 (T idH) P (hLift idH)
  have hPair0:∀i j o,(actualOrderedLiftRoute o ((T idH).lift j-(T idH).lift i)).length≤K:=
    fun i j o=>(hPair0' i j o).trans hK0
  have hRoot0:∀i o,(actualOrderedLiftRoute o ((T idH).lift i)).length≤K:=
    fun i o=>(hRoot0' i o).trans hK0
  have hLift0:∀i:I,(canonicalRoute ((T idH).lift i)).length≤K:=by
    intro i
    rw [←actualOldOrderedLiftRouteLenEq432 (Equiv.refl _) _]
    exact hRoot0 i _
  obtain ⟨hMaskU,hWeak⟩:=actualOldNativeAllChannelSelectedWeakFromSector432 (hNM:=hNM)
    T V axialDecode member decode δF δQ Cn U a β hδQ S row v cut flag Sf Sn Bad tag r
    P hLift χ aF aN A R haF haN hAF hAN hA hχ hSector hR
    D K hD hL2 hK hLift0 hPair0 hRoot0 hP hPC hSmall hPass hMask hf hn ε hε hF hFs hQ haFit hMem
  have hBQ:0≤BQ:=by dsimp [BQ];positivity
  have hDq:=actualOldNativeAllChannelGatedDQWeakPrice432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a β hδQ
    sites r tag P hLift ε hε.le hF.le hFs hMaskU hMem hWeak
  obtain ⟨hBaff,hrowA,hcolA⟩:=actualOldNativeAllChannelCanonicalWeightedCaps432 (hNM:=hNM)
    T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
    J hHist hJ κmin hmin hκhist hRow P hLift lam ρ BQ hρ.le hlamρ hBQ hlamm hDq
  obtain ⟨hrow,hcol⟩:=actualOldNativeSelectedGramFromMixedPhysicalRows432 N M step.L sites r tree AA
    (actualOldNativeAllChannelRowAnchor432 N M step.L) ρ B hρ.le hBaff hrowA hcolA
  have hprop:=(Classical.choose_spec (actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
      (step:=step) (I:=I) row P δF δQ hcd hκ hL2 hF hFs hQ hδQ)).2
  have hL:=hprop N M hNM T (hLift idH) hFloorPeriod hCoarsePeriod hFinePeriod TagA TagB Flag
    axialDecode member decode Cn V a β steps v cut flag Sf Sn Bad r tag U UF dchart cfrozen χfrozen
    χ aF aN A haF haN hAF hAN hLower hχ hMem0 hSector hFloorRadius hFloorRadius2
  exact ⟨hBaff,hrowA,hcolA,hL,hrow,hcol⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalWeightedFloorFromSector432
