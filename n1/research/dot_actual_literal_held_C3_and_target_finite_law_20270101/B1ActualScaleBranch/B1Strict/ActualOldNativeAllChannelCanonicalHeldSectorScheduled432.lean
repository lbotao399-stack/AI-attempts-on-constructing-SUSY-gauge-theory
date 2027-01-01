import ActualOldNativeAllChannelCanonicalHeldSectorBranch432
import ActualOldNativeCanonicalSectorScalarThreshold432
import ActualOldNativeCanonicalSectorStageGeometry432
import ActualOldNativeAllChannelCanonicalCovarianceFromSector432
import ActualOldNativeCanonicalHeldSeedTreeReentryOnly432
import ActualOldNativeCanonicalUsedHeldSectorBranch432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance b1HeldN20 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1HeldM20 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1HeldMetric20 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1HeldNonempty20 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:PS M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:PS M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites0"=>generatedSeedSites Xbar step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Col"=>ActualOldDirectCol432 N
local notation "AA"=>A0
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance b1HeldActive20 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (used:Finset (ActualOldOrdinaryActiveCol432 N M step.L
  (generatedSeedSites (registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v
    (centeredReplica (n:=N.val) step.L V) (centeredReplica (n:=N.val) step.L V) V
    (rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn)
      (centeredReplica (n:=N.val) step.L V) a β hδQ) cut) step.L flag Sf Sn Bad)
  r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)))
variable (unused:ActualOldOrdinaryActiveCol432 N M step.L
  (generatedSeedSites (registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v
    (centeredReplica (n:=N.val) step.L V) (centeredReplica (n:=N.val) step.L V) V
    (rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn)
      (centeredReplica (n:=N.val) step.L V) a β hδQ) cut) step.L flag Sf Sn Bad)
  r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)(y a0:ℝ)
local notation "Uheld" x:arg =>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF
  (Real.sqrt y)⁻¹ (actualHeldCompletion used x unused)
local notation "Qheld" x:arg =>rawPredictor432 G (Uheld x) a β hδQ
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites0 r tree
local notation "mu"=>actualOldNativeUsedSelectedRealGaussian432 Win A0 used y a0
theorem actualOldNativeAllChannelCanonicalHeldSectorScheduled432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (χ:ℝ→ℝ)(aF aN A:ℝ)(haF:0<aF)(haN:0<aN)(hAF:2*aF≤A)(hAN:2*aN≤A)(hA:0≤A)
    (hχ:∀z,4≤z→χ z=0)
    (hL2:2≤step.L)
    (hGeomRadius:Classical.choose (actualOldNativeCanonicalSectorStageGeometry432 step.L P step.hL).2.2.2.2≤r)
    (hGeomPeriod:Classical.choose (actualOldNativeCanonicalSectorPeriodGeometry432 step.L P step.hL)≤M.val)
    (ε:ℝ)(hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)
    (hMem:∀h e,sb h e=true→∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (J:ℕ)(hHist:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκhist:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (lam ρ:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hcd:0<row.cdfine)(hκ:0<step.κ)(hy:0<y)(ha0:0<a0)(hM:1<M.val)
    (hSmallA:A<Classical.choose (actualOldNativeCanonicalSectorScalarThreshold432 (step:=step) (I:=I)
      row P (actualOldNativeCanonicalSectorStageD432 step.L P) (actualOldNativeCanonicalSectorStageK432 step.L P)
      ε δF δQ hε hcd hκ hL2 hF hFs hQ hδQ))
    (hMem0:∀e d,member e (decode e d)=(T idH).member d)
    (hLarge:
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
      let hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).1
      let hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).2.1
      let hB:0≤Bw:=by dsimp [Bw];positivity
      Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 step.L m ρ Bw hm hm1 hρ hB)≤r):
    let Psec:=fun x:used→ℝ=>actualOldNativeOriginalSectorProduct432 S step row v (Uheld x) Ubar V (Qheld x)
      cut Sf Sn χ aF aN
    ((∃x:used→ℝ,Psec x≠0)∧((Win).cov A0).PosDef∧IsProbabilityMeasure mu)∨
      ((∀x:used→ℝ,Psec x=0)∧(∀F:(used→ℝ)→ℝ,∀x,F x*Psec x=0)∧
       ∀ν:Measure (used→ℝ),∀F:(used→ℝ)→ℝ,(∫x,F x*Psec x∂ν)=0):=by
  let K:=actualOldNativeCanonicalSectorStageK432 step.L P
  let D:=actualOldNativeCanonicalSectorStageD432 step.L P
  let Rn:=actualOldNativeCanonicalSectorStageR432 step.L P
  have hGeom:=actualOldNativeCanonicalSectorStageGeometry432 step.L P step.hL
  have hK:=hGeom.1
  have hD:=hGeom.2.1
  have hf:=hGeom.2.2.1
  have hn:=hGeom.2.2.2.1
  have hr0:=(Classical.choose_spec hGeom.2.2.2.2).2 r hGeomRadius
  have hPeriod:=(Classical.choose_spec (actualOldNativeCanonicalSectorPeriodGeometry432 step.L P step.hL)).2 M.val hGeomPeriod
  have hScalar:=(Classical.choose_spec (actualOldNativeCanonicalSectorScalarThreshold432 (step:=step) (I:=I)
      row P D K ε δF δQ hε hcd hκ hL2 hF hFs hQ hδQ)).2 A hA hSmallA
  have hK0:step.L+8*P≤K:=by unfold K actualOldNativeCanonicalSectorStageK432;omega
  have hFloorPeriod:2*(5*step.L+12*P)+1<N.val:=by rw [hNM];exact hPeriod.1
  have hCoarsePeriod:2*(60*(5*step.L+12*P)+20)+2<M.val:=hPeriod.2.1
  have hFinePeriod:2*(2*step.L+2*(step.L+8*P)+2)+2<N.val:=by rw [hNM];exact hPeriod.2.2.1
  have hP:2*(2*step.L+2*K+2)+2<N.val:=by rw [hNM];exact hPeriod.2.2.2.1
  have hPC:2*D+2<M.val:=hPeriod.2.2.2.2
  exact actualOldNativeAllChannelCanonicalHeldSectorBranch432 (hNM:=hNM)
    T V axialDecode member decode δF δQ Cn a β hδQ steps row v cut flag Sf Sn Bad tag r UF dchart cfrozen χfrozen used unused y a0
    P hLift χ aF aN A (Rn:ℝ) haF haN hAF hAN hA hχ hr0.1
    D K hD hL2 hK hK0 hP hPC hScalar.2.1 hScalar.2.2.1 (by exact_mod_cast hf) (by exact_mod_cast hn)
    ε hε hF hFs hQ hScalar.2.2.2 hMem J hHist hJ κmin hmin hκhist hRow lam ρ hρ hlamρ hlamm hcd hκ hy ha0 hM
    hScalar.1 hFloorPeriod hCoarsePeriod hFinePeriod hr0.2.1 hr0.2.2 hMem0 hLarge

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalHeldSectorScheduled432
