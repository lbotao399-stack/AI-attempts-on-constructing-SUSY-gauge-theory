import ActualRawSharedFrameRadiusJan02
import ActualCorrectedLiteralT0ReferenceJan02

/-! Bind the raw predictor complete-read radius to the actual
fresh literal T0, not a radius chosen from a fitted table.
P=(J+3)L, fixed at stage construction before the delay.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {N M:ℕ+}{TagA TagB:Type}
  [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (cutF:Paper.Lattice N)(V:Config M.val)(order:Site M.val→FrameOrder)
variable (hs:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "T"=>actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF V order hs
local notation "B"=>actualOldNativeT0Radius432 step.L step.J
local notation "Box"=>(Fin 4→Fin step.L)
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)(member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Box)→TagB)(δF δQ Cn:ℝ)
local notation "G"=>actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn

theorem actualFreshLiteralT0LiftBoundJan02(i:I)(μ:Fin 4):
    |(T.sites actualFirstIdentityChannel432).lift i μ|≤(B:ℤ):=by
  change |actualOldNativeT0Lift432 step.L step.J i μ|≤(B:ℤ)
  exact actualOldNativeT0LiftBounds432 step.L step.J i μ

theorem actualFreshLiteralRawBondRadiusJan02(e:Link M.val)(l:Link N.val)
    (hl:l∈rawBondCompleteReads432 G e):
    ∃y:Site M.val,(y=e.1∨y=advance e.1 e.2)∧
      dist (toNativeSite y) (nativeCenteredParent (m:=M.val) step.L l.1)≤(12*B+step.L+2:ℕ):=
  actualRawSharedBondParentRadiusJan02 T axialDecode member decode δF δQ Cn B
    (actualFreshLiteralT0LiftBoundJan02 cutF V order hs) e l hl

theorem actualFreshLiteralRawFrameRadiusJan02(x:Site M.val)(l:Link N.val)
    (hl:l∈rawFrameCompleteReads432 G x):
    dist (toNativeSite x) (nativeCenteredParent (m:=M.val) step.L l.1)≤(12*B+2:ℕ):=
  actualRawSharedFrameParentRadiusJan02 T axialDecode member decode δF δQ Cn B
    (actualFreshLiteralT0LiftBoundJan02 cutF V order hs) x l hl

end
end Step17Source.Occupied.Marked
