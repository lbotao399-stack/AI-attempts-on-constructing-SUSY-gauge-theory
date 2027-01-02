import ActualExplicitMeasuredSymmetricReadJan02
import ActualCorrectedSymSharpReadTriangleJan02

/-! Actual same-law three physical chart shapes on the literal
master/base/held reentry. All original physical raw/repair read
agreement proofs may differ by pair; the chosen path label does
not. Source-only native candidate. -/
namespace Step17Source.Occupied.ExplicitMeasuredSymmetricReadJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitStationaryPhysicalReadJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.OriginalMeasuredVariableGraphJan02
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
noncomputable section
variable {N M:ℕ+}{Read Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (U1 U2 U3 V1 V2 V3:Config N.val)(W1 W2 W3:Config M.val)
variable (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
variable (raw repaired assignment colRead incomingRead:Link N.val→List Read)
variable (coarse:Link M.val→List Read)
variable (hsub:∀e b,b∈rawColumnRead N M C.gaugeStep.L F raw coarse e→b∈colRead e)
variable {a12 a23 a13:Read→Prop}
variable (hr12:∀l,(∀b∈raw l,a12 b)→U1 l=U2 l)
variable (hv12:∀l,(∀b∈repaired l,a12 b)→V1 l=V2 l)
variable (hi12:∀l,(∀b∈incomingRead l,a12 b)→V1 l=V2 l)
variable (hc12:∀l,(∀b∈coarse l,a12 b)→W1 l=W2 l)
local notation "D12"=>actualMaskedFieldAgreement_of_original_reads N M C.gaugeStep.L C.cutF C.cutC
  assigned F d0 χ U1 U2 V1 V2 W1 W2 raw repaired assignment colRead incomingRead coarse
  hsub hr12 hv12 hi12 hc12
variable (hr23:∀l,(∀b∈raw l,a23 b)→U2 l=U3 l)
variable (hv23:∀l,(∀b∈repaired l,a23 b)→V2 l=V3 l)
variable (hi23:∀l,(∀b∈incomingRead l,a23 b)→V2 l=V3 l)
variable (hc23:∀l,(∀b∈coarse l,a23 b)→W2 l=W3 l)
local notation "D23"=>actualMaskedFieldAgreement_of_original_reads N M C.gaugeStep.L C.cutF C.cutC
  assigned F d0 χ U2 U3 V2 V3 W2 W3 raw repaired assignment colRead incomingRead coarse
  hsub hr23 hv23 hi23 hc23
variable (hr13:∀l,(∀b∈raw l,a13 b)→U1 l=U3 l)
variable (hv13:∀l,(∀b∈repaired l,a13 b)→V1 l=V3 l)
variable (hi13:∀l,(∀b∈incomingRead l,a13 b)→V1 l=V3 l)
variable (hc13:∀l,(∀b∈coarse l,a13 b)→W1 l=W3 l)
local notation "D13"=>actualMaskedFieldAgreement_of_original_reads N M C.gaugeStep.L C.cutF C.cutC
  assigned F d0 χ U1 U3 V1 V3 W1 W3 raw repaired assignment colRead incomingRead coarse
  hsub hr13 hv13 hi13 hc13
local notation "f"=>actualCenteredFineCut N C.gaugeStep.L C.cutF
local notation "c"=>actualCenteredCoarseCut M C.cutC
local notation "rf"=>correctedFineRead N M C.gaugeStep.L assigned F raw repaired assignment coarse
local notation "rX"=>fineReadOfOriginal N C.gaugeStep.L C.cutF colRead
local notation "rY"=>fineReadOfOriginal N C.gaugeStep.L C.cutF rf
local notation "rV"=>fineReadOfOriginal N C.gaugeStep.L C.cutF incomingRead
local notation "rC"=>coarseReadOfOriginal M C.cutC coarse
local notation "X1"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L W1 U1 F d0 χ)
local notation "Y1"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L W1 U1 V1 assigned F d0 χ)
local notation "Vs1"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF V1
local notation "Us1"=>centeredCoarseOfOriginal M C.cutC W1
local notation "G1"=>explicitIncomingBank prior C.spinStep Y1 f rY C.a
local notation "X2"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L W2 U2 F d0 χ)
local notation "Y2"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L W2 U2 V2 assigned F d0 χ)
local notation "Vs2"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF V2
local notation "Us2"=>centeredCoarseOfOriginal M C.cutC W2
local notation "G2"=>explicitIncomingBank prior C.spinStep Y2 f rY C.a
local notation "X3"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF (rawColumn C.gaugeStep.L W3 U3 F d0 χ)
local notation "Y3"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF
  (maskFrozenFine C.gaugeStep.L W3 U3 V3 assigned F d0 χ)
local notation "Vs3"=>centeredFineOfOriginal N C.gaugeStep.L C.cutF V3
local notation "Us3"=>centeredCoarseOfOriginal M C.cutC W3
local notation "G3"=>explicitIncomingBank prior C.spinStep Y3 f rY C.a
local notation "g12"=>explicitIncomingBankRead Y1 Y2 rY D12.compatible prior C.spinStep f C.a
local notation "Wick12" z=>actualExplicitMeasuredSymmetricWickRead T prior U1 U2 V1 V2 W1 W2 assigned F d0 χ
  raw repaired assignment colRead incomingRead coarse hsub hr12 hv12 hi12 hc12 z
local notation "g23"=>explicitIncomingBankRead Y2 Y3 rY D23.compatible prior C.spinStep f C.a
local notation "Wick23" z=>actualExplicitMeasuredSymmetricWickRead T prior U2 U3 V2 V3 W2 W3 assigned F d0 χ
  raw repaired assignment colRead incomingRead coarse hsub hr23 hv23 hi23 hc23 z
local notation "g13"=>explicitIncomingBankRead Y1 Y3 rY D13.compatible prior C.spinStep f C.a
local notation "Wick13" z=>actualExplicitMeasuredSymmetricWickRead T prior U1 U3 V1 V3 W1 W3 assigned F d0 χ
  raw repaired assignment colRead incomingRead coarse hsub hr13 hv13 hi13 hc13 z
theorem actualExplicitMeasuredSymmetricWickTriangleJan02(z:ℂ):
    ActualExplicitMasterWickTriangleJan02 (Wick12 z) (Wick13 z) (Wick23 z):=by
  have hG:ActualPhysicalShapeTriangleJan02 g12.liftIso g23.liftIso g13.liftIso:=by
    rw [explicitIncomingBankReadLiftIsoJan02,explicitIncomingBankReadLiftIsoJan02,explicitIncomingBankReadLiftIsoJan02]
    cases prior <;> intro i j p <;> rfl
  exact actualCorrectedSymSharpReadTriangleJan02 C.spinHs C.spinStep
    X1 X2 X3 Y1 Y2 Y3 Vs1 Vs2 Vs3 Us1 Us2 Us3 f c C.η C.K C.a rX rY rV rC G1 G2 G3
    D12.column D12.compatible D12.incoming D12.coarse g12
    D23.column D23.compatible D23.incoming D23.coarse g23
    D13.column D13.compatible D13.incoming D13.coarse g13 hG z
end
end Step17Source.Occupied.ExplicitMeasuredSymmetricReadJan02
