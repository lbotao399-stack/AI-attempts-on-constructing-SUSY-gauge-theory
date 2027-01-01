import ActualOldNativeAllChannelCanonicalSelectedRows432
import ActualOldNativeSameBorelSelectedDQGaugeRebound432

/-! Actual identity chosen record of the native canonical copied A
has the original gauge-transformed DQ coefficient on true raw successful
site/bond events. The copied input, not sampled U, owns the derivative. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))(V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "D"=>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)(member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
theorem actualOldNativeAllChannelChosenBondIdentity432(e:Link M.val):
    D e=actualFirstSharedSiteBondRecord432 N M step.L step.J
      (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) (T idH) Ubar) step.hL hNM e:=by
  dsimp only [actualOldNativeAffineChosenBond432,actualOldNativeAffineChosenTable432]
  rw [actualOldNativeAffineSignedFieldIdentity432]

include β hδQ in
set_option maxHeartbeats 1500000 in
theorem actualOldNativeAllChannelCopiedIdentityGauge432
    (q:ActualOldDirectCol432 N)(g:Site N.val→SU2)(e:Link M.val)(c:Fin 3)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G Ubar e.1)(hR:rawSiteOK432 G Ubar (advance e.1 e.2))
    (hBond:rawBondOK432 G Ubar a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T idH).member d):
    actualOldDirectReferenceDQValue432 N Ubar (D e) c q=
      ∑d:Fin 3,adjColor ((g (D e).rootL)⁻¹) c d*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g Ubar)
          (actualOldProtectedRecordGauge432 N g (D e))
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d:=by
  rw [actualOldNativeAllChannelChosenBondIdentity432 (hNM:=hNM) T V e]
  exact actualOldNativeSameBorelSelectedDQGauge432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
    Ubar q g a β hδQ e c hδ hsmall hL hR hBond hmember
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCopiedIdentityGauge432
