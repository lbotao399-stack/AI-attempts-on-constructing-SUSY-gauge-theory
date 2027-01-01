import ActualOldNativeCopiedDQParentGauge432
import ActualOldNativeGeneratedNoiseSelectorFixed432
import ActualOldNativeAllChannelCanonicalSelectedRows432
/-! Actual generated canonical selected fine rows on same original
geometry/tree, true parent gauge covariance; frozen affine values
are not involved in L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualReplicaParent851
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

theorem actualOldNativeSelectedNoiseParentGauge432(g:Site M.val→SU2)(V:Config M.val)(h:H)
    (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hGood:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=true→
      rawSiteOK432 G[h] Us[V,h] e.1 ∧ rawSiteOK432 G[h] Us[V,h] (advance e.1 e.2)∧ rawBondOK432 G[h] Us[V,h] a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d):
    let V':=actualOldLocalGaugeField432 g V
    (∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2*
      (A[V',UF']).L (h,.inr (e,c)) (q.1,k))=
      ∑k:Fin 3,adjColor (g (actualOldNativeAffineSignedSite432 h e.1)) c k*(A[V,UF]).L (h,.inr (e,k)) q:=by
  intro V'
  have he:=actualOldNativeAffineSelectNoiseFixed432 (hNM:=hNM) T V' V sites r tree h e
  by_cases hs:actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r tree h e=true
  · have hS:=hGood hs
    simp only [actualOldNativeAllChannelCanonicalSelectedRows432,actualOldNativeAllChannelSelectedAffineRows432,he,hs,if_true,actualOldNativeAllChannelRawL432]
    have hp:=actualOldNativeCopiedDQParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ g V h e c q
      hδ hsmall hS.1 hS.2.1 hS.2.2 hmember
    calc
      _=(Real.sqrt (1/384:ℝ)*(-Real.sqrt step.κ))*(∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2*
        actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V' h e c (q.1,k)):=by
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
      _=_:=by rw [hp,Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  · simp [actualOldNativeAllChannelCanonicalSelectedRows432,actualOldNativeAllChannelSelectedAffineRows432,he,hs]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedNoiseParentGauge432
