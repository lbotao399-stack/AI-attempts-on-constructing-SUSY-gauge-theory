import ActualOldNativeAllChannelGatedDQWeakPrice432
import ActualOldNativeAllChannelCanonicalWeightedGram432
import ActualOldNativeAllChannelCanonicalWeightedCaps432
import ActualOldNativeSelectedGramFromMixedPhysicalRowsUnified432
import ActualOldNativeSignedAnchorEllPrice432
import ActualOldNativeAnchorEnvelopeToWeightedCaps432
import ActualOldNativeAllChannelDQCanonicalRadius432
import ActualOldNativeAllChannelGatedEnvelope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeInverseShell851
  XuGap.Sprint19 XuGap.ActualPrincipalPathPower851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2200000

variable {N M:ℕ+}
local instance b1Aff432N7 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M7 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric7 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldDirectCol432 N
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1Aff432Nonempty7 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "X" h:arg =>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut h
local notation "Af" h:arg f:arg =>nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)
local notation "An" h:arg e:arg =>toNativeSite (actualOldNativeAffineSignedSite432 h e.1)
local notation "Ac" q:arg =>actualOldNativePhysicalColumnAnchor432 N M step.L q
local notation "Ra"=>actualOldNativeAllChannelRowAnchor432 N M step.L
local notation "DF" h:arg f:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q
local notation "DQ" h:arg e:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q

local notation "Gh" h:arg =>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Dh" h:arg e:arg =>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e

theorem actualOldNativeAllChannelCanonicalWeakGram432
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (lam ρ ε:ℝ)(hρ:0≤ρ)(hlamρ:ρ<lam)(hε:0≤ε)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hMask:∀h e,sb h e=true→ rawSiteOK432 (Gh h) ((Us) h) e.1∧
      rawSiteOK432 (Gh h) ((Us) h) (advance e.1 e.2)∧rawBondOK432 (Gh h) ((Us) h) a e)
    (hMem:∀h e, sb h e=true→∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hWeak:∀h e,sb h e=true→∀q:Col,∃g:XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2,
      ∑d:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g ((Us) h))
        (actualOldProtectedRecordGauge432 N g (Dh h e)) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d-
        actualFirstRecordRootedBondLinear432 (Dh h e)
          (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,d)))^2≤ε^2):
    let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
    let RF:=(4:ℝ)/(step.L:ℝ)+2
    let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
    let F0:=12*Real.exp (lam*RF)
    let N0:=3*BQ*Real.exp (lam*RQ)
    let K:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
    let B:=K*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
    (∀i:Col,∑q:Col,weightAbs (actualOldNativeColumnDist432 N M step.L) ρ
      (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M step.L sites r
        (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)) A) i q≤B^2+1)∧
    (∀q:Col,∑i:Col,weightAbs (actualOldNativeColumnDist432 N M step.L) ρ
      (fullSelectedGram (actualOldOrdinaryNativeWindows432 N M step.L sites r
        (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)) A) i q≤B^2+1):=by
  intro BQ E RF RQ F0 N0 K B
  have hBQ:0≤BQ:=by unfold BQ;positivity
  have hD:=actualOldNativeAllChannelGatedDQWeakPrice432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ
    sites r tag P hLift ε hε hδ hsmall hMask hMem hWeak
  exact actualOldNativeAllChannelCanonicalWeightedGram432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen J hA hJ κmin hmin hκ hRow
    P hLift lam ρ BQ hρ hlamρ hBQ hlamm hD

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalWeakGram432
