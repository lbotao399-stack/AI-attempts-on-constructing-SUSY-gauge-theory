import ActualOldNativeAllChannelCanonicalWeightedFloorFromSector432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeAllChannelCanonicalWeakInverse432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualPrincipalPathPower851
open XuGap.ActualPhysicalWindowResidual851 XuGap.ActualResolventExponential851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000
variable {N M:ℕ+}
local instance b1SectorN117a : NeZero N.val:=⟨N.ne_zero⟩
local instance b1SectorM117a : NeZero M.val:=⟨M.ne_zero⟩
local instance b1SectorMetric117a : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1SectorNonempty117a : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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
local instance b1SectorActive117a : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
theorem actualOldNativeAllChannelCanonicalInverseFromSector432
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
    (hMem0:∀e d,member e (decode e d)=(T idH).member d)
    (u:ℝ)(hu:0≤u):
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
    let Mx:=Bw+2
    let γ:=splitRate ρ (1+Bw/Mx) ((Mx-m)/Mx)
    let C:=(Mx+u)⁻¹*splitConstant ρ (1+Bw/Mx) ((Mx-m)/Mx)
    let Kinv:=C*actualOldNativeInverseShellCap432 step.L γ
    let O:=actualOldNativeCanonicalWindowRoster432 N step.L r
    let Ddist:=actualOldNativeColumnDist432 N M step.L
    0<m∧m<Mx∧0<γ∧
      (Mx•(1:Matrix Col Col ℝ)-GG).PosSemidef∧
      (∀i j:Col,|((GG+u•1)⁻¹) i j|≤C*Real.exp (-γ*Ddist i j))∧
      (∀i j:Col,|actualRtilde GG O u i j|≤C*Real.exp (-γ*Ddist i j))∧
      ((∀i:Col,∑j:Col,weightAbs Ddist (γ/2) (GG+u•1)⁻¹ i j≤Kinv)∧
       (∀j:Col,∑i:Col,weightAbs Ddist (γ/2) (GG+u•1)⁻¹ i j≤Kinv))∧
      ((∀i:Col,∑j:Col,weightAbs Ddist (γ/2) (actualRtilde GG O u) i j≤Kinv)∧
       (∀j:Col,∑i:Col,weightAbs Ddist (γ/2) (actualRtilde GG O u) i j≤Kinv)):=by
  intro BQ E RF RQ F0 N0 Kmat B m Bw Mx γ C Kinv O Ddist
  have hPhys:=actualOldNativeAllChannelCanonicalWeightedFloorFromSector432 (hNM:=hNM)
    T V axialDecode member decode δF δQ Cn U a β hδQ steps row v cut flag Sf Sn Bad tag r UF dchart cfrozen χfrozen
    P hLift χ aF aN A R haF haN hAF hAN hA hχ hSector hR
    D K hD hL2 hK hK0 hP hPC hSmall hPass hMask hf hn ε hε hF hFs hQ haFit hMem
    J hHist hJ κmin hmin hκhist hRow lam ρ hρ hlamρ hlamm hcd hκ hLower
    hFloorPeriod hCoarsePeriod hFinePeriod hFloorRadius hFloorRadius2 hMem0
  have hL:(GG-m•(1:Matrix Col Col ℝ)).PosSemidef:=hPhys.2.2.2.1
  have hrow:∀i,∑j,weightAbs Ddist ρ GG i j≤Bw:=hPhys.2.2.2.2.1
  have hcol:∀j,∑i,weightAbs Ddist ρ GG i j≤Bw:=hPhys.2.2.2.2.2
  have hU:(Mx•(1:Matrix Col Col ℝ)-GG).PosSemidef:=
    actualOldNativeGramUpperFromWeighted432 N M step.L sites r tree AA ρ Bw hρ.le hrow hcol
  obtain ⟨hm,hm1,_,_,_,_⟩:=actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ
  change 0<m at hm
  change m≤1 at hm1
  have hB:0≤Bw:=by unfold Bw;positivity
  have hM:m<Mx:=by unfold Mx Bw;linarith [sq_nonneg B]
  have hMp:0<Mx:=hm.trans hM
  have hW:1≤1+Bw/Mx:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(Mx-m)/Mx:=div_pos (by linarith) hMp
  have hql:(Mx-m)/Mx<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hz:∀i,Ddist i i=0:=fun _=>dist_self _
  have hd:∀i j,0≤Ddist i j:=fun _ _=>dist_nonneg
  have ht:∀i j k,Ddist i j≤Ddist i k+Ddist k j:=fun _ _ _=>dist_triangle _ _ _
  have hFull:∀i j:Col,|((GG+u•1)⁻¹) i j|≤C*Real.exp (-γ*Ddist i j):=fun i j=>
    actualResolventUniformExp GG m Mx u hm hM hu hL hU Ddist ρ Bw hρ hB hz hd ht hrow i j
  have hWin:∀i j:Col,|actualRtilde GG O u i j|≤C*Real.exp (-γ*Ddist i j):=fun i j=>
    actualSelectedOwnWindowUniformInverse432 GG O m Mx u hm hM hu hL hU Ddist ρ Bw hρ hB hz hd ht hrow i j
  exact ⟨hm,hM,hγ,hU,hFull,hWin,
    actualOldNativeInverseAndOwnWindowCaps432 N M step.L step.hL hNM GG O m Mx u ρ Bw hm hM hu hρ hB hL hU hrow⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalInverseFromSector432
