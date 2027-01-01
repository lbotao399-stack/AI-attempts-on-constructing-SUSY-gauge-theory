import ActualOldNativePhysicalRowsMovingBorelCoarseBase432
import ActualOldNativeMandatoryRawActionCore432
import ActualOldNativePhysicalRowsMovingBound432
import ActualOldNativeAllChannelHeldEnergyBank432
import ActualOldNativeRawPredictorUniformBorel432
/-! Actual full all-H raw original six-row action is Borel on the
moving raw field. Exact sixRows_identity reduces to original
fine/noise base minus fixed coarse base, no independent fitted input.
Same Q is the actual uniform small-threshold selected predictor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualEnergyOccurrence851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {Z:Type}[MeasurableSpace Z]
variable {N M:ℕ+}
local instance b1RawActionBorelNW9417:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawActionBorelMW9417:NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)(Q:Z→Config M.val)(cut:ℕ)
local notation "X"=>fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut
local notation "D"=>fun x:Z=>(X x).eval
theorem actualOldNativeMovingRawSixSumBound432(x0:Z):
    actualFiniteBounded432 (fun x:Z=>∑l:(RawRow (RegisteredFace N.val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredComplement M.val)),rawValue (D x) l):=by
  have he:(fun x:Z=>∑l:(RawRow (RegisteredFace N.val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredComplement M.val)),rawValue (D x) l)=
      fun x:Z=>(∑p:RegisteredFace N.val,fineBase (D x) p)+
        (∑b:RegisteredBond M.val,noiseBase (D x) b)-
        (∑q:RegisteredFace M.val,coarseBase (D x0) q):=by
    funext x
    rw [rawAllRows]
    have hC:(∑q:RegisteredFace M.val,coarseBase (D x) q)=(∑q:RegisteredFace M.val,coarseBase (D x0) q):=by
      apply Finset.sum_congr rfl
      intro q _
      exact actualOldNativeMovingRowCoarseBaseFixed432 S step row v U Ubar W Q cut x x0 q
    rw [hC]
  rw [he]
  apply actualFiniteBoundedSub432 _ _ _ (actualFiniteBoundedConst432 _)
  apply actualFiniteBoundedAdd432
  · apply actualFiniteBoundedSum432
    intro p
    exact actualOldNativeMovingFineBaseBound432 S step row v U Ubar W Q cut p
  · apply actualFiniteBoundedSum432
    intro b
    exact actualOldNativeMovingNoiseBaseBound432 S step row v U Ubar W Q cut b

end
end Step17Source.Occupied.Marked
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance b1RawActionBorelN2W9417:NeZero N.val:=⟨N.ne_zero⟩
local instance b1RawActionBorelM2W9417:NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][DecidableEq TagA][Fintype TagB][Nonempty TagB]
local instance b1RawActionBorelNEW9417:Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
 (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
 (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Draw"=>actualOldNativeAllChannelMovingEnergy432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
 a β hδQ steps row v cut
theorem actualOldNativeAllChannelRawActionBound432(w:H→ℝ):
    actualFiniteBounded432 (fun U:Config N.val=>actualOldNativeMandatoryRawAction432 (Draw U) w):=by
  unfold actualOldNativeMandatoryRawAction432
  apply actualFiniteBoundedSum432
  intro h
  apply actualFiniteBoundedMul432 _ _ (actualFiniteBoundedConst432 _)
  exact actualOldNativeMovingRawSixSumBound432 S step row v
    (fun U:Config N.val=>actualOldNativeAffineSignedField432 U h)
    (actualOldNativeAffineSignedField432 Ubar h) (actualOldNativeAffineSignedField432 V h)
    (fun U:Config N.val=>actualOldNativeAffineSignedField432 (rawPredictor432 G U a β hδQ) h) cut Ubar

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMovingRawSixSumBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelRawActionBound432
