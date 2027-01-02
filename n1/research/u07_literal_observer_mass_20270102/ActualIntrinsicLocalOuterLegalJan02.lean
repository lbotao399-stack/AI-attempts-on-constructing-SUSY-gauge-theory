import ActualExplicitOuterSampleChartJan02
import ActualExplicitRHSPhysicalRepairCapJan02
import ActualCorrectedLiteralT0ReferenceJan02

/-! Actual fixed physical outer chart receipt used in the
local-only compiler. This is the literal original master
predicate on the same sampled forest, T0 seam, repair
pair and positive narrow trial. It is not an arbitrary
local/global admission Boolean. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairInstructionJoint948
open XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{I J TagA TagB Pad:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (V:Config M.val)
variable (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I) C.gaugeStep C.hNM C.cutF V)
variable (seam:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=C.gaugeStep) C.cutF V)
variable (v:ActualPhysicalRowScalars)(b:ℕ)(y:ℝ)(β:ℂ)
variable (HF HC C0F C0C:ℕ)
variable (refF refC:(Fin 4→ℕ)→List (XuGap.ActualNativeFaceSelectorBall851.Index→SU2))
variable (radF radC:ℕ→ℝ)
variable (RF:ActualOldRHSRepairInstruction432 (n:=N.val))(RC:ActualOldRHSRepairInstruction432 (n:=M.val))
variable (KF KC:ℕ→ℕ)(etaF etaC d0:ℝ)(χ:ℝ→ℝ)
local notation "Repair"=>ActualExplicitRepairPairStageReceiptJan02 HF HC C0F C0C refF refC
  radF radC RF RC KF KC etaF etaC d0 C.η χ

/-- Exact original common chart domain, with current r the
literal actual b (not an independent adjustable radius).
Original selected sample and repair records are fixed in the
caller and must also be used by the local physical chart. -/
def actualIntrinsicLocalFixedOuterChartLegalJan02:Prop:=
  C.forest=actualExplicitOuterSampleForestJan02 sample C.gaugeStep C.hNM ∧
  HEq T0 (actualCorrectedLiteralT0ReferenceJan02 (hNM:=C.hNM) C.cutF V
    (actualExplicitOuterSampleFrameOrderJan02 sample) seam) ∧
  Repair ∧ 0<y ∧ 0<v.t ∧ 0<v.tc ∧ 0≤(b:ℝ) ∧ 0<β.re ∧ y≤2*β.re

end
end Step17Source.Occupied.Marked
