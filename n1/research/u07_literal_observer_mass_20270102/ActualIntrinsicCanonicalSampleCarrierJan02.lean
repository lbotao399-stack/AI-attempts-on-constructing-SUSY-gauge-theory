import ActualIntrinsicCanonicalOuterSampleReentryJan02
import ActualExplicitClassicalGaugeCarrierJan02

/-! One fixed original pre-sector gauge carrier, with only
the actual outer raw sample's forest rebound at stage entry.
History, meshes, measured prior, row constants, spin/gauge
steps, cuts and fitted couplings are not regenerated. The
actual stationary numerical germ is evaluated using the
original sample forest; no arbitrary compileRef callback.
Source-only; actual common template import not replayed. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualCompleteRepairTreeLiftSeamSource
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{Read J TagA TagB Pad:Type}
 [Fintype J][Nonempty J][DecidableEq J]
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (Sref:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>Sref.template.common
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)

/-- Literal original fresh actual sampled forest. This is the
only field override of the old fixed stage carrier. The
stationary measured candidate reads this same current native
forest as prescribed by its original physical germ. -/
def actualIntrinsicCanonicalSampleCarrierJan02:
    ActualExplicitClassicalGaugeCarrierJan02 N M Read J:=
  let C' := {C with forest:=actualExplicitOuterSampleForestJan02 sample C.gaugeStep C.hNM}
  let T' := {Sref.template with common:=C'}
  {Sref with template:=T'}

local notation "S"=>actualIntrinsicCanonicalSampleCarrierJan02 Sref sample

theorem actualIntrinsicCanonicalSampleCarrierForestJan02:
    S.template.common.forest=actualExplicitOuterSampleForestJan02 sample
      S.template.common.gaugeStep S.template.common.hNM:=rfl

theorem actualIntrinsicCanonicalSampleCarrierFixedGaugeStepJan02:
    S.template.common.gaugeStep=C.gaugeStep:=rfl

theorem actualIntrinsicCanonicalSampleCarrierFixedSpinStepJan02:
    S.template.common.spinStep=C.spinStep:=rfl

theorem actualIntrinsicCanonicalSampleCarrierFixedHistoryJan02:
    S.before=Sref.before∧S.template.common.gaugeHs=C.gaugeHs∧
      S.template.common.spinHs=C.spinHs:=⟨rfl,rfl,rfl⟩

theorem actualIntrinsicCanonicalSampleCarrierFixedRowJan02:
    S.topRow=Sref.topRow∧S.topMeshes=Sref.topMeshes∧
      S.template.common.row=C.row:=⟨rfl,rfl,rfl⟩

theorem actualIntrinsicCanonicalSampleCarrierFixedCutJan02:
    S.template.common.cutF=C.cutF∧S.template.common.cutC=C.cutC∧
      S.template.common.spinCutF=C.spinCutF∧S.template.common.spinCutC=C.spinCutC:=⟨rfl,rfl,rfl,rfl⟩

theorem actualIntrinsicCanonicalSampleCarrierFixedScalarsJan02:
    S.template.common.a=C.a∧S.template.common.η=C.η∧S.template.common.K=C.K:=⟨rfl,rfl,rfl⟩

end
end Step17Source.Occupied.Marked
