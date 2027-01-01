import ActualOldNativeReplicaParentGauge432
import ActualOldNativeAllChannelCopiedAffineRows432
import ActualOldRegisteredSameLevelGaugeCoreUnified432
/-! Actual finite corrected-history copied fine contour coefficient
under true parent cell gauge and exact signed channel. -/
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
open Matrix
set_option maxHeartbeats 2000000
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
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "X[" V "," W "," h "]" => actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn a b hδQ steps row v W cut h
theorem actualOldNativeCopiedEllParentGauge432(g:Site M.val→SU2)(V W W':Config M.val)(h:H)
    (f u:RegisteredFace N.val):
    let gs:=fun x:Site N.val=>g (physicalParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h x))
    Matrix.of (fun c d=>(X[actualOldLocalGaugeField432 g V,W',h]).ell (f,c) (u,d))=
      actualOldNativeAdjointReal432 (gs f.1)*Matrix.of (fun c d=>(X[V,W,h]).ell (f,c) (u,d))*
        (actualOldNativeAdjointReal432 (gs u.1))ᵀ:=by
  intro gs
  let U:=actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h
  have hc:=actualOldGaugeCanonicalCoefficientBlock432
    (restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot))
    U gs cut f.1 u.1 f.2 u.2
  unfold actualOldNativeAllChannelCopiedInput432 registeredOrdinaryInput
  dsimp only
  rw [actualOldNativeSignedReplicaParentGauge432 step.L hNM V g]
  exact hc
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedEllParentGauge432
