import ActualOldNativeDirectDQGaugeAllColorsNonzero432
import ActualOldNativeSameBorelGaugeReferenceNonzero432
import ActualOldNativeSignedColumnGaugeIntertwiner432
import ActualOldNativeAdjointForwardColor432
import ActualOldNativeSignedFineCenter432
import ActualOldNativeAllChannelCopiedAffineRows432
/-! True copied signed DQ physical row under arbitrary coarse-cell
gauge. Same chosen original Borel bank and selected branch. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851 XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
set_option maxHeartbeats 3000000
local notation "H" => ActualOldNativeAffineChannel432
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G[" h "]" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Us[" V "," h "]" => actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
include b hδQ in
theorem actualOldNativeCopiedDQParentGauge432(g:Site M.val→SU2)(V:Config M.val)(h:H)
    (e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G[h] Us[V,h] e.1)
    (hR:rawSiteOK432 G[h] Us[V,h] (advance e.1 e.2))
    (hBond:rawBondOK432 G[h] Us[V,h] a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d):
    (∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2*
      actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T (actualOldLocalGaugeField432 g V) h e c (q.1,k))=
      ∑k:Fin 3,adjColor (g (actualOldNativeAffineSignedSite432 h e.1)) c k*
        actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e k q:=by
  let U:=centeredReplica (n:=N.val) step.L V
  let gf:=fun x:Site N.val=>g (physicalParent (m:=M.val) step.L x)
  let gs:=fun x:Site N.val=>gf (actualOldNativeAffineSignedSite432 h x)
  let Us:=actualOldNativeAffineSignedField432 U h
  let C:=g (actualOldNativeAffineSignedSite432 h e.1)
  have hCenter:gs (fineCenter step.L step.hL hNM e.1)=C:=by
    dsimp [gs,gf,C]
    rw [actualOldNativeSignedFineCenter432 step.L step.hL hNM h e.1,fineCenterParent]
  let D:=fun d:Fin 3=>fun p:ActualOldDirectCol432 N=>actualOldDirectReferenceDQValue432 N Us
    (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) (T h) Us) step.hL hNM e) d p
  let D':=fun d:Fin 3=>fun p:ActualOldDirectCol432 N=>actualOldDirectReferenceDQValue432 N (actualOldLocalGaugeField432 gs Us)
    (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) (T h) (actualOldLocalGaugeField432 gs Us)) step.hL hNM e) d p
  let E:=fun p:ActualOldDirectCol432 N=>∑d:Fin 3,adjColor C c d*D d p
  have hc:∀p:Link N.val,∀d:Fin 3,(∑k:Fin 3,adjColor (gs p.1) k d*D' c (p,k))=E (p,d):=by
    intro p d
    apply actualOldNativeAdjointForwardColor432 C (fun k=>D k (p,d))
      (fun k=>∑j:Fin 3,adjColor (gs p.1) j d*D' k (p,j)) _ c
    intro k
    have hn:=actualOldNativeSameBorelGaugeReferenceNonzero432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
      a b hδQ gs Us e (p,d) hδ hsmall hL hR hBond hmember
    have hh:=actualOldNativeDirectDQGaugeAllColorsNonzero432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
      a b hδQ gs Us e (p,d) k hδ hsmall hL hR hBond hmember hn
    rw [hCenter] at hh
    exact hh
  have hv:=actualOldNativeSignedPhysicalColumnGauge432 gf U h (D' c) E hc q.1 q.2
  unfold actualOldNativeAllChannelPhysicalDQ432 actualOldNativeAffineChosenBond432 actualOldNativeAffineChosenTable432
  dsimp only
  rw [actualOldNativeSignedReplicaParentGauge432 step.L hNM V g,actualOldNativeReplicaParentGauge432 step.L hNM V g]
  change (∑k:Fin 3,adjColor (gf q.1.1) k q.2*
    actualOldNativeAffinePhysicalColumn432 (actualOldLocalGaugeField432 gf U) h (D' c) (q.1,k))=
    ∑k:Fin 3,adjColor C c k*actualOldNativeAffinePhysicalColumn432 U h (D k) q
  rw [hv]
  unfold actualOldNativeAffinePhysicalColumn432 E
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro d _;ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedDQParentGauge432
