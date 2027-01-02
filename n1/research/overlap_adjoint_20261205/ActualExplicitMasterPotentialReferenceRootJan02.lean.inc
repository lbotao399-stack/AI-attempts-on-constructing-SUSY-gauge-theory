-- Import ActualIntrinsicOptionReferenceRootMassJan02.
-- Insert inside ActualGlobalMaster after actualExplicitMasterPotentialEmittedLeafJan02
-- (or after the chronological scale receipt is in scope). The carrier must be
-- instantiated with the ONE fixed pre-sector reference W/D/SL path shape,
-- not the possibly varying current primary shape.
section PotentialOriginalReferenceMass
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualExteriorCoefficientRead851
variable (treeW:Site M.val→FrameOrder→ℝ)
variable (treeUnit:∀s,∑t:FrameOrder,treeW s t=1)
local notation "LeafRef"=>ActualExplicitMasterPotentialShapeLeafJan02
local notation "SampleRef"=>ActualOldReverseWholeRawSample432 M.val TagA TagB FrameOrder (Link N.val) Pad
local notation "OutRef"=>SignedSlot (Slot M.val)
local notation "Len"=>actualOldRHSCycleLenPair432 N.val M.val rF rC
local notation "AuxRef"=>ActualOldRHSAuxPair432 N.val M.val
local notation "FrameRef"=>ActualOldRHSFramePair432 N.val M.val
local notation "ExtRef"=>CoeffExt (Out:=OutRef)
local notation "LabelRef"=>LeafRef×Finset OutRef

/-- Literal potential ROOT population on the immutable reference
physical key/assignment/read record. No realized image, no
new mark partition, no selected output-basis volume. -/
def actualExplicitMasterPotentialReferenceRootWeightJan02
    (x0:ℝ)(ratio:ℕ→ℕ)(level:ℕ)(root:NativeSite M.val)(Acover ρ:ℝ)
    (q:LabelRef):ℝ:=
  let X:=(actualExplicitMasterPotentialEmittedLeafJan02 q.1).X
  if root∈X then Real.exp (Acover*actualHistoricalCoverNumberJan02
    (actualHistoricalOutputCoverJan02 x0 ratio level) X)*ρ^q.2.card else 0

theorem actualExplicitMasterPotentialReferenceRootWeightNonnegJan02
    (x0:ℝ)(ratio:ℕ→ℕ)(level:ℕ)(root:NativeSite M.val)(Acover ρ:ℝ)(hρ:0≤ρ)
    (q:LabelRef):
    0≤actualExplicitMasterPotentialReferenceRootWeightJan02 x0 ratio level root Acover ρ q:=by
  unfold actualExplicitMasterPotentialReferenceRootWeightJan02
  dsimp only
  split
  · exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg hρ _)
  · rfl

-- This single source must be the actual
-- actualIntrinsicCanonicalCompleteReferenceLeafJan02 from the
-- same pre-sector leaf and the exact sample reentry theorem;
-- there is no separate Boolean presence or value argument.
variable (compileRef:LeafRef→SampleRef→Colours Len→(AuxRef→PhysicalSignedTagGroup)→
    (FrameRef→SU2)→(FrameRef→ℝ)→Option ExtRef)

/-- Literal complete original reference coefficient, retaining
the actual same fixed held V; the physical moving-U likelihood
was already included in the original local trace scalar. -/
def actualExplicitMasterPotentialReferenceCoefficientJan02
    (l:LeafRef)(out:Finset OutRef):ℂ:=
  actualIntrinsicOriginalLocalAuxOptionCoeffJan02
    (fun _ : Unit=>V) treeW treeUnit () Len compileRef l out

def actualExplicitMasterPotentialReferenceRootMassJan02
    (x0:ℝ)(ratio:ℕ→ℕ)(level:ℕ)(root:NativeSite M.val)(Acover ρ:ℝ):ℝ:=
  ∑q:LabelRef, actualExplicitMasterPotentialReferenceRootWeightJan02
    x0 ratio level root Acover ρ q *
    ‖actualExplicitMasterPotentialReferenceCoefficientJan02 treeW treeUnit compileRef q.1 q.2‖

/-- Same-sample pointwise rooted mass of the actual single
local Option source; inactive leaf contributes zero, not an
extra empty component. This is the sum to be bounded by the
physical all-role tree/graded estimate before auxiliary integration. -/
def actualExplicitMasterPotentialSampleRootMassJan02
    (x0:ℝ)(ratio:ℕ→ℕ)(level:ℕ)(root:NativeSite M.val)(Acover ρ:ℝ)
    (s:SampleRef)(c:Colours Len)(a:AuxRef→PhysicalSignedTagGroup)
    (g:FrameRef→SU2)(p:FrameRef→ℝ):ℝ:=
  ∑q:LabelRef,actualExplicitMasterPotentialReferenceRootWeightJan02
    x0 ratio level root Acover ρ q*
    ‖actualIntrinsicOptionObserverJan02 Len compileRef q.1 q.2 s c a g p‖

theorem actualExplicitMasterPotentialReferenceRootMassLeJan02
    (x0:ℝ)(ratio:ℕ→ℕ)(level:ℕ)(root:NativeSite M.val)(Acover ρ:ℝ)(hρ:0≤ρ)
    (treePositive:∀s t,0≤treeW s t)(hl:∀c,cycleTotal (Len c)≠0)
    (hB:∀q:LabelRef,ActualIntrinsicOptionJointBorelJan02 Len compileRef q.1 q.2)
    (Cfin:LabelRef→ℝ)(hCfin:∀q,0≤Cfin q)
    (hCap:∀q:LabelRef,ActualIntrinsicOptionPointCapJan02 Len compileRef q.1 q.2 (Cfin q))
    (R:ℝ)(hRoot:∀s c a g p,
      actualExplicitMasterPotentialSampleRootMassJan02 compileRef x0 ratio level root Acover ρ s c a g p≤R):
    actualExplicitMasterPotentialReferenceRootMassJan02 treeW treeUnit compileRef
      x0 ratio level root Acover ρ≤R:=by
  exact actualIntrinsicOriginalReferenceRootMassJan02
    (fun _ : Unit=>V) treeW treeUnit () Len compileRef treePositive hl
    (actualExplicitMasterPotentialReferenceRootWeightJan02 x0 ratio level root Acover ρ)
    (actualExplicitMasterPotentialReferenceRootWeightNonnegJan02 x0 ratio level root Acover ρ hρ)
    hB Cfin hCfin hCap R hRoot

end PotentialOriginalReferenceMass
