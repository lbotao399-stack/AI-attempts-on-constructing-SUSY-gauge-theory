import ActualIntrinsicCanonicalOuterSampleReentryJan02
import ActualOldNativeLiteralT0Tags432

/-! Fresh public local Option reentry uses literal original I,
axial tag and complete bond-offset push roster, not a generic
I plus an assumed identification. All actual sample fields
retain their original tag values. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}{Pad:Type}[Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
local notation "TagA"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "TagB"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty TagB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
variable (V:Config M.val)(sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (cutF:Paper.Lattice N)
variable (seam:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V)
variable (δF δQ:ℝ)(hδQ:δQ≤1)

def actualIntrinsicLiteralReferenceAxialDecodeJan02:Site M.val→TagA→I×FrameOrder:=fun _ t=>t
def actualIntrinsicLiteralReferenceBondMemberJan02:Link M.val→TagB→I:=fun _ t=>t.val
def actualIntrinsicLiteralReferenceBondDecodeJan02:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB:=
  fun _ d=>actualOldNativeT0BondDecode432 step.L step.J d

def actualIntrinsicLiteralReferenceT0Jan02:=
  actualIntrinsicCanonicalSampleT0Jan02 sample step hNM V cutF seam

def actualIntrinsicLiteralReferenceQcopyJan02:Config M.val:=
  actualIntrinsicCanonicalSampleQcopyJan02 sample step hNM V
    (actualIntrinsicLiteralReferenceAxialDecodeJan02 (M:=M) step)
    (actualIntrinsicLiteralReferenceBondMemberJan02 (M:=M) step)
    (actualIntrinsicLiteralReferenceBondDecodeJan02 (M:=M) step)
    δF δQ hδQ

theorem actualIntrinsicLiteralReferenceTagExactJan02:
    (∀x (t:TagA),actualIntrinsicLiteralReferenceAxialDecodeJan02 (M:=M) step x t=t)∧
    (∀e (t:TagB),actualIntrinsicLiteralReferenceBondMemberJan02 (M:=M) step e t=t.val)∧
    (∀e d,actualIntrinsicLiteralReferenceBondDecodeJan02 (M:=M) step e d=
      actualOldNativeT0BondDecode432 step.L step.J d):=⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

end
end Step17Source.Occupied.Marked
