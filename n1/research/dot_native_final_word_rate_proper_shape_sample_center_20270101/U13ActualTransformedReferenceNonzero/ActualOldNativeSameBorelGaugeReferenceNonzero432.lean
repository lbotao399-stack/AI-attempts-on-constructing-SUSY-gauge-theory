import ActualOldNativeSameBorelProtectedDQGeneralGauge432
/-! Exact same Borel actual DQ column block with arbitrary local
fine gauge and actual coarse root gauge. Input and output are the
literal adjoint rotations of the native stored links. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualRepairCompatiblePair851
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "D[" U "," e "]" => actualFirstSharedSiteBondRecord432 N M step.L step.J
    (actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U) step.hL hNM e
include b hδQ in
theorem actualOldNativeSameBorelGaugeReferenceNonzero432(g:Site N.val→SU2)(U:Config N.val)(e:Link M.val)
    (q:ActualOldDirectCol432 N)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    actualOldDirectReferencePredictorMatrix432 N (actualOldLocalGaugeField432 g U) D[actualOldLocalGaugeField432 g U,e]≠0:=by
  let U':=actualOldLocalGaugeField432 g U
  have hF:δF≤actualOldNativeUniformDeltaF432:=hsmall
  have hL':rawSiteOK432 G U' e.1:=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U e.1).2 hL
  have hR':rawSiteOK432 G U' (advance e.1 e.2):=
    (actualOldNativeSharedRawSiteOKGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U (advance e.1 e.2)).2 hR
  have hBond':rawBondOK432 G U' a e:=
    (actualOldNativeRawBondOKFullGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a hδQ e hδ hF).2 hBond
  have h1:=actualOldNativeSameBorelSelectedDQDirection432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U' (actualOldDirectFrameInput432 N q) a b hδQ e hδ hsmall hL' hR' hBond' hmember
  rw [←h1.1]
  exact actualOldNativeFundamentalNonzero432 _
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelGaugeReferenceNonzero432
