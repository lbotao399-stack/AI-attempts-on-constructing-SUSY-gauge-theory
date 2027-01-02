import ActualFirstMeasuredFiniteRoster432
import B7ActualFirstVariableCorrectedHeldGraphLog432

/-! Exact direct fixed-older-reference Gout of actual first step
evaluated on original corrected external repaired Ustar. This source
candidate leaves the original held W/X read callbacks, wave and all
existing finite-family types unchanged. The count+physical-length keep
is the complete registered finite set from the companion proof, not a
new selected Gaussian draw. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
variable {N M:ℕ+}{Read FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)
variable (tree:ActualStationaryPaperTree (N*2))(lower:ℤ)

/-- Same actual output repaired Ustar, centered once. The first
fixed −1 reference source is measured from the complete stationary
force, independently of held Gaussian Z. -/
def actualFirstDirectCorrectedMeasuredGout432:
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let p:=actualFirstCorrectedPair A step.L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest (0:A.used→ℝ)
  actualFirstMeasuredEmittedGout432 step hNM cutF cutC tree η K a readColumn readC lower
    (actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC p.original.Ustar))

local notation "Gout" => actualFirstDirectCorrectedMeasuredGout432 A step hNM cutF cutC U gf gc CF CC
  fitF fitC aF aC d0 χ forest η K a readColumn readC tree lower

def actualFirstDirectCorrectedMeasuredGraphBank432(z:A.used→ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualFirstCorrectedVariableHeldGraphBank A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave Gout z

/-- Same original finite-family constructor. No change in held
coordinate dimension, read callbacks, or original scalar/graph
ledger. The keep is the actual original dependent Path key type. -/
def actualFirstDirectCorrectedMeasuredGraphFamily432
    (keep:∀ i j,Finset ((actualFirstDirectCorrectedMeasuredGraphBank432 A step hNM
      cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a readF readColumn readC
      wave tree lower (0:A.used→ℝ)).Path i j)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M):=
  actualFirstCorrectedVariableHeldGraphFamily A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a readF readColumn readC
    wave Gout keep

end Step17Source.Occupied.Marked.OlderReferenceFirst
