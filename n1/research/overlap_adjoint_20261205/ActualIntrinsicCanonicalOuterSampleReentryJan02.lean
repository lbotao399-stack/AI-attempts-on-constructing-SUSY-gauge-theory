import ActualIntrinsicCanonicalMeasuredMasterNativeJan02
import ActualIntrinsicOriginalLocalAuxReadJan02

/-! Literal original raw and correlated auxiliary sample
projection for canonical local compiler. Source-only; use
the genuinely admitted fixed repair cell data/rank/net,
not a numerical choice made after local presence. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairInstructionJoint948
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{TagA TagB Pad:Type}
 [Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
 [Fintype Pad][Fintype FrameOrder]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (sample:ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(V:Config M.val)
variable (cutF:Paper.Lattice N)
variable (seam:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF V)
local notation "I"=>ActualOldNativeT0Label432 step.L step.J
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ:ℝ)(hδQ:δQ≤1)
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
variable (HF HC C0F C0C:ℕ)
local notation "rF"=>1000*HF
local notation "rC"=>1000*HC
variable (auxColours:Colours (actualOldRHSCycleLenPair432 N.val M.val rF rC))
variable (auxMarks:ActualOldRHSAuxPair432 N.val M.val→PhysicalSignedTagGroup)
variable (auxFrames:ActualOldRHSFramePair432 N.val M.val→SU2)
variable (numberingF:(ActualOldRHSFiniteColorRecord432 rF×ActualOldRHSFiniteMarkRecord432 rF)→ℕ)
variable (numberingC:(ActualOldRHSFiniteColorRecord432 rC×ActualOldRHSFiniteMarkRecord432 rC)→ℕ)
variable (rankF rankC:Finset ℕ→ℕ)
variable (referenceNetF referenceNetC:(Fin 4→ℕ)→List (XuGap.ActualNativeFaceSelectorBall851.Index→SU2))
local notation "AF"=>DisplacementFields (n:=N.val) (384*rF)
local notation "AC"=>DisplacementFields (n:=M.val) (384*rC)
local notation "MF"=>ScaledMarks N.val PhysicalSignedTagGroup
local notation "MC"=>ScaledMarks M.val PhysicalSignedTagGroup
variable (geoF:∀a:AF,∀m:MF,0<instructionLaw (384*rF) (a,m)→
  ActualOldRHSCellGeometryReceipt432 HF C0F (actualOldRHSDecodedSiteColor432 HF numberingF a m) rankF)
variable (geoC:∀a:AC,∀m:MC,0<instructionLaw (384*rC) (a,m)→
  ActualOldRHSCellGeometryReceipt432 HC C0C (actualOldRHSDecodedSiteColor432 HC numberingC a m) rankC)
variable (sitesF:∀a:AF,∀m:MF,∀hp:0<instructionLaw (384*rF) (a,m),
  ∀P:actualOldRHSPhysicalCells432 HF (actualOldRHSDecodedSiteColor432 HF numberingF a m) rankF C0F,
    (actualOldRHSRectSites432 P.val).Nonempty)
variable (sitesC:∀a:AC,∀m:MC,∀hp:0<instructionLaw (384*rC) (a,m),
  ∀P:actualOldRHSPhysicalCells432 HC (actualOldRHSDecodedSiteColor432 HC numberingC a m) rankC C0C,
    (actualOldRHSRectSites432 P.val).Nonempty)

/-- The full actual chosen repair pair from the SAME sampled
correlated instruction word and marks. No separate coarse
or fine recolouring or independently selected local repair. -/
def actualIntrinsicCanonicalSampleFineRepairJan02:ActualOldRHSRepairInstruction432 (n:=N.val):=
  actualOldRHSInstructionFromPhysicalSample432 HF C0F numberingF rankF
    referenceNetF geoF sitesF (actualOldRHSFineColors432 N.val M.val rF rC auxColours)
      (actualOldRHSFineMarks432 N.val M.val rF rC auxMarks)
def actualIntrinsicCanonicalSampleCoarseRepairJan02:ActualOldRHSRepairInstruction432 (n:=M.val):=
  actualOldRHSInstructionFromPhysicalSample432 HC C0C numberingC rankC
    referenceNetC geoC sitesC (actualOldRHSCoarseColors432 N.val M.val rF rC auxColours)
      (actualOldRHSCoarseMarks432 N.val M.val rF rC auxMarks)

/-- Actual raw T0 and all fixed copied coordinates from the
literal original sample before fitted coefficients. -/
def actualIntrinsicCanonicalSampleT0Jan02:=
  actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF V
    (actualExplicitOuterSampleFrameOrderJan02 sample) seam

def actualIntrinsicCanonicalSampleQcopyJan02:Config M.val:=
  actualExplicitFreshQcopyJan02 sample step hNM V axialDecode member decode δF δQ
    (4*((2*(step.J+3)*step.L+1:ℕ):ℝ)) hδQ

def actualIntrinsicCanonicalSampleUFJan02:Config N.val:=
  actualExplicitOuterSampleFrozenFieldJan02 sample

def actualIntrinsicCanonicalSampleForestJan02:ActualAuxiliaryForestPaths N.val:=
  actualExplicitOuterSampleForestJan02 sample step hNM

/-- The original auxiliary frame and priority read carriers
may be put on their disjoint sum for the donor common-X
interface. Unused priority coordinates on the frame summand
and unused Haar coordinates on the seed summand are proof
padding with unit measures, not additional physical choices. -/
abbrev ActualIntrinsicCanonicalAuxFramePriorityJan02 (N M:ℕ+):Type:=
  ActualOldRHSFramePair432 N.val M.val⊕
    (RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val))

def actualIntrinsicCanonicalAuxFramesJan02
    (g:ActualIntrinsicCanonicalAuxFramePriorityJan02 N M→SU2):
    ActualOldRHSFramePair432 N.val M.val→SU2:=g∘Sum.inl

def actualIntrinsicCanonicalAuxPriorityJan02
    (t:ActualIntrinsicCanonicalAuxFramePriorityJan02 N M→ℝ):
    RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)→ℝ:=t∘Sum.inr

end
end Step17Source.Occupied.Marked
