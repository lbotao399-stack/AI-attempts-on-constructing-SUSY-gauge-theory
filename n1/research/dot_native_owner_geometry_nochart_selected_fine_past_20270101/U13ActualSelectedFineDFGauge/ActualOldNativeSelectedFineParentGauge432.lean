import ActualOldNativeRawFineRowParentGauge432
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

theorem actualOldNativeSelectedFineParentGauge432(g:Site M.val→SU2)(V:Config M.val)(h:H)
    (f:RegisteredFace N.val)(i:Fin 2)(c:Fin 3)(q:ActualOldDirectCol432 N):
    let gs:=fun x:Site N.val=>g (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
    let V':=actualOldLocalGaugeField432 g V
    (∑k:Fin 3,adjColor (g (physicalParent (m:=M.val) step.L q.1.1)) k q.2*
      (A[V',UF']).L (h,.inl (f,i,c)) (q.1,k))=
      ∑k:Fin 3,adjColor (gs f.1) c k*(A[V,UF]).L (h,.inl (f,i,k)) q:=by
  intro gs V'
  by_cases hs:actualOldNativeAffineSelectFine432 (step:=step) sites r tree cut h f=true
  · simp only [actualOldNativeAllChannelCanonicalSelectedRows432,actualOldNativeAllChannelSelectedAffineRows432,hs,if_true]
    exact actualOldNativeRawFineRowParentGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a b hδQ steps row v cut
      g V V V' h f i c q
  · simp [actualOldNativeAllChannelCanonicalSelectedRows432,actualOldNativeAllChannelSelectedAffineRows432,hs]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFineParentGauge432
