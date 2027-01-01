import ActualOldNativeCanonicalSelectedGramParentGaugeSplit432
import ActualOldNativeColorBlockPrincipalGaugeClassical432
/-! Actual original canonical local determinant negative-log gauge
invariance under same true physical selected Gram and midpoint. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
local notation "H" => ActualOldNativeAffineChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
variable (UF UF':Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A[" V "," F "]" => actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag F dchart cfrozen χfrozen
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
local notation "G[" h "]" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Us[" V "," h "]" => actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Col"=>ActualOldDirectCol432 N
local notation "GG[" V "," F "]"=>fullSelectedGram Win (A[V,F])
theorem actualOldNativeCanonicalDetLocalGaugeLog432(g:Site M.val→SU2)(V:Config M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hGood:∀h:H,∀e:Link M.val,actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=true→
      rawSiteOK432 G[h] Us[V,h] e.1 ∧ rawSiteOK432 G[h] Us[V,h] (advance e.1 e.2)∧ rawBondOK432 G[h] Us[V,h] a e)
    (hmember:∀h:H,∀e:Link M.val,∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (Aflat:Matrix Col Col ℝ)(m:ℝ)(hm:0<m)
    (hA:(GG[V,UF]-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hA':(GG[actualOldLocalGaugeField432 g V,UF']-m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hF:(Aflat-m•(1:Matrix Col Col ℝ)).PosSemidef)(e:Link N.val):
    actualOldNativeDetLocalPairNegativeLog432 step.L r (GG[actualOldLocalGaugeField432 g V,UF']) Aflat e=
    actualOldNativeDetLocalPairNegativeLog432 step.L r (GG[V,UF]) Aflat e:=by
  let gf:=fun x:Link N.val=>g (physicalParent (m:=M.val) step.L x.1)
  have hG:=actualOldNativeCanonicalSelectedGramParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut sites r tag UF UF' dchart cfrozen χfrozen g V hδ hsmall hGood hmember
  apply actualOldNativeDetWindowLocalGaugeLog432 step.L r e _ _ _ gf m hm hA hA' hF
  rw [hG]
  exact actualOldNativeColorBlockPrincipalGaugeClassical432 (actualOldNativeDetPhysicalLinkWindow432 step.L r e) gf (GG[V,UF])
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalDetLocalGaugeLog432
