import ActualOldNativeAllChannelCanonicalAffineSourceAndFloorFromSectorBadCoherent432
import ActualOldNativeSameTagEmptyFlatWeightedGram432
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualNativeInverseShell851
open scoped BigOperators Matrix
noncomputable section
section
variable {I:Type}[Fintype I][Nonempty I]
private theorem jointPriceWeightedDifference432
    (d:I→I→ℝ)(ρ B0 Bf:ℝ)(A Aflat:Matrix I I ℝ)
    (hρ:0≤ρ)(hd:∀i j,0≤d i j)
    (hR:∀i,∑j,(|A i j| * Real.exp (ρ*d i j))≤B0)
    (hC:∀j,∑i,(|A i j| * Real.exp (ρ*d i j))≤B0)
    (hFR:∀i,∑j,(|Aflat i j| * Real.exp (ρ*d i j))≤Bf)
    (hFC:∀j,∑i,(|Aflat i j| * Real.exp (ρ*d i j))≤Bf):
    0≤B0+Bf ∧
      (∀i,∑j,|(A-Aflat) i j|≤B0+Bf) ∧
      (∀j,∑i,|(A-Aflat) i j|≤B0+Bf):=by
  classical
  have hW (M:Matrix I I ℝ)(i j:I):|M i j|≤(|M i j| * Real.exp (ρ*d i j)):=by
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ (hd i j)))
  have hpt (i j:I):|(A-Aflat) i j|≤(|A i j| * Real.exp (ρ*d i j))+(|Aflat i j| * Real.exp (ρ*d i j)):=by
    change |A i j-Aflat i j|≤_
    have habs:|A i j-Aflat i j|≤|A i j|+|Aflat i j|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (A i j) (-Aflat i j)
    exact habs.trans (add_le_add (hW A i j) (hW Aflat i j))
  have r0 i:∑j,|(A-Aflat) i j|≤B0+Bf:=by
    calc
      _≤∑j, ((|A i j| * Real.exp (ρ*d i j))+(|Aflat i j| * Real.exp (ρ*d i j))):=
        Finset.sum_le_sum (fun j _=>hpt i j)
      _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add (hR i) (hFR i)
  have c0 j:∑i,|(A-Aflat) i j|≤B0+Bf:=by
    calc
      _≤∑i, ((|A i j| * Real.exp (ρ*d i j))+(|Aflat i j| * Real.exp (ρ*d i j))):=
        Finset.sum_le_sum (fun i _=>hpt i j)
      _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add (hC j) (hFC j)
  refine ⟨?_,r0,c0⟩
  obtain ⟨i⟩:= (inferInstance : Nonempty I)
  exact (Finset.sum_nonneg (fun _ _=>abs_nonneg _)).trans (r0 i)
end
end
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualPrincipalPathPower851
open scoped BigOperators Matrix
open MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
variable {N M:ℕ+}
local instance b7JointMatrixN16Source : NeZero N.val:=⟨N.ne_zero⟩
local instance b7JointMatrixM16Source : NeZero M.val:=⟨M.ne_zero⟩
local instance b7JointMatrixMetric16Source : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b7JointMatrixNonempty16Source : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(U:Config N.val)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Q"=>rawPredictor432 G U a β hδQ
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (J:ℕ)(κmin D0:ℝ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin D0
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "X"=>registeredOrdinaryInput S step row v U Ubar V Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset (NativeSite M.val))
local notation "sites"=>generatedSeedSites X step.L id Sf Sn Bad
variable (tag:PS M.val→FrameOrder)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag

variable (r:ℝ)
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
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
local instance b7JointMatrixActive16Source : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites r tree):=Classical.decEq _
local notation "Flat"=>actualOldNativeSameTagEmptyFlatGram432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
theorem actualOldNativeCanonicalJointMatrixPricesFromSectorBad432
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
    (hHist:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hmin:0<κmin)(hκhist:∀s∈steps,κmin≤s.κ)
    (lam ρ:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hcd:0<(row).cdfine)(hκ:0<step.κ)
    (hLower:A<Classical.choose (actualOldNativeAllChannelCanonicalFloorFromOriginalSector432
      (step:=step) (I:=I) row P δF δQ hcd hκ hL2 hF hFs hQ hδQ))
    (hFloorPeriod:2*(5*step.L+12*P)+1<N.val)
    (hCoarsePeriod:2*(60*(5*step.L+12*P)+20)+2<M.val)
    (hFinePeriod:2*(2*step.L+2*(step.L+8*P)+2)+2<N.val)
    (hFloorRadius:((60*(5*step.L+12*P)+20+3+(2*step.L+2*(step.L+8*P)+4)/step.L:ℕ):ℝ)≤10*r)
    (hFloorRadius2:((60*(5*step.L+12*P)+20+6:ℕ):ℝ)≤10*r)
    (hMem0:∀e d,member e (decode e d)=(T idH).member d)
    (hOdd:step.L%2=1)(hL3:3≤step.L)(hJ4:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (hκs:κmin≤step.κ)(hD0:0≤D0)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D0)
    (hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D0≤(step.L:ℝ)^2)
    (ht:0≤v.tc)(hrsel:0<v.rsel)(hσ:v.rsel⁻¹≤actualOldNativeScheduledFiveRate432 J step.J κmin D0/2)
    (At:ℝ)(ht0:0≤v.t)(hAt:0≤At)(htc:v.tc≤At*v.t)
    (hBad:Bad=actualOldNativeOutputBadSites432 S step row v U Ubar V Q cut)
    (hSharpPeriod:2*(2*((step.L+8*P)/step.L)+3)+2<M.val)
    (hFineRadius:(cut:ℝ)/(step.L:ℝ)+3≤10*r-((cut+4:ℕ):ℝ)/(step.L:ℝ)-2)
    (hNoiseRadius:((2*((step.L+8*P)/step.L)+5:ℕ):ℝ)+1≤10*r-((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)-2)
    (hSharpSmall:3*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))<1)
    (hSharpPass:3*(((step.L+8*P)/step.L+4:ℕ):ℝ)*(6*v.tc*(2*((2*((step.L+8*P)/step.L)+3:ℕ):ℝ)+2))<δF)
    (hs:0<cfrozen*v.t)(hχf:∀x,0≤χfrozen x∧χfrozen x≤1)(hSupport:∀x,χfrozen x≠0→x≤2):
    let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
    let RF:=(4:ℝ)/(step.L:ℝ)+2
    let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
    let F0:=12*Real.exp (lam*RF)
    let N0:=3*BQ*Real.exp (lam*RQ)
    let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt (row).cdfine*F0+E*F0+Real.sqrt step.κ*N0)
    let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
    let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) (row).cdfine step.κ
    let Bw:ℝ:=B^2+1
    let d:=actualOldNativeColumnDist432 N M step.L
    0<m ∧ 0≤2*Bw ∧
      (GG-m•(1:Matrix Col Col ℝ)).PosSemidef ∧
      (Flat-m•(1:Matrix Col Col ℝ)).PosSemidef ∧
      (∀i,∑j,|(GG-Flat) i j|≤2*Bw) ∧ (∀j,∑i,|(GG-Flat) i j|≤2*Bw):=by
  intro BQ E RF RQ F0 N0 Kmat B m Bw d
  obtain ⟨hB,hrow,hcol,hFloor,hR0,hC0,hf0,hj⟩:=actualOldNativeAllChannelCanonicalAffineSourceAndFloorFromSectorBad432 (hNM:=hNM)
    T V axialDecode member decode δF δQ Cn U a β hδQ steps v cut J κmin D0 Sf Sn Bad tag r UF dchart cfrozen χfrozen
    P hLift χ aF aN A R haF haN hAF hAN hA hχ hSector hR D K hD hL2 hK hK0 hP hPC hSmall hPass hMask hf hn ε hε hF hFs hQ haFit hMem
    hHist hJ hmin hκhist lam ρ hρ hlamρ hlamm hcd hκ hLower hFloorPeriod hCoarsePeriod hFinePeriod hFloorRadius hFloorRadius2 hMem0
    hOdd hL3 hJ4 hJK hKJ hκs hD0 hDen hBlock ht hrsel hσ At ht0 hAt htc hBad hSharpPeriod hFineRadius hNoiseRadius hSharpSmall hSharpPass hs hχf hSupport
  have hRow:=actualOldNativeC3ScheduledRowChoice432 J step.J κmin D0 hmin
  obtain ⟨hFlat,hRF,hCF⟩:=actualOldNativeSameTagEmptyFlatWeightedGram432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn a β hδQ steps row v cut tag r dchart cfrozen χfrozen
    P hLift J hHist hJ κmin hmin hκhist hRow lam ρ ε hρ hlamρ hε.le hlamm hcd hκ hF hFs hQ hFloorPeriod hMem0
  have hd:∀i j,0≤d i j:=by intro i j; exact dist_nonneg
  have hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) (row).cdfine step.κ hcd hκ).1
  obtain ⟨hC,hDiffR,hDiffC⟩:=jointPriceWeightedDifference432 d ρ Bw Bw GG Flat hρ.le hd hR0 hC0 hRF hCF
  refine ⟨hm,?_,hFloor,hFlat,?_,?_⟩
  · simpa only [two_mul] using hC
  · intro i;simpa only [two_mul] using hDiffR i
  · intro j;simpa only [two_mul] using hDiffC j
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalJointMatrixPricesFromSectorBad432
