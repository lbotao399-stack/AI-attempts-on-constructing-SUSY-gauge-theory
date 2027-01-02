import ActualFirstDirectOlderUncutRows432
import B7ActualFirstCorrectedMeasuredStationaryHeldGraph432
import B7ActualFirstCorrectedMeasuredStationaryHeldScalar432

/-! Source-only measured graph/log reentry with the direct fixed
physical no-hole reference row producer, instead of the opaque
selected protected table's stationary Q2.  All original selected
physical fields, compatible W, raw column X, incoming Vstar, coarse
Ustar and numerical kept path subtypes remain exactly as before. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948
variable {N M:ℕ+}{Read FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (tree:ActualStationaryPaperTree (N*2))
variable (A:ActualFirstHeldPhysicalCoordinates N I R)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)
variable (inc:ActualStationaryAxisIncidence M)
local notation "Jref"=>actualFixedDirectHardJet432 step hNM cutF cutC tree

def actualDirectFixedReferenceGout432 :
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let p:=actualFirstCorrectedPair A step.L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest (0:A.used→ℝ)
  actualFirstMeasuredGoutFromHardJet432 step.L (step.J-1) step.hL Jref
    cutF cutC η K a readColumn readC inc
    (actualCenteredCoarseField M cutC
      (actualNativeFieldToPaper M cutC p.original.Ustar))

def actualDirectFixedReferenceGraphBank432 (z:A.used→ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  actualFirstCorrectedVariableHeldGraphBank A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave
    (actualDirectFixedReferenceGout432 step hNM cutF cutC tree A U gf gc
      CF CC fitF fitC aF aC d0 χ forest η K a readColumn readC inc) z

def actualDirectFixedReferenceGraphFamily432
    (keep:∀ i j,Finset ((actualDirectFixedReferenceGraphBank432 step hNM
      cutF cutC tree A U gf gc CF CC fitF fitC aF aC d0 χ forest
      η K a readF readColumn readC wave inc (0:A.used→ℝ)).Path i j)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  actualFirstCorrectedVariableHeldGraphFamily A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave
    (actualDirectFixedReferenceGout432 step hNM cutF cutC tree A U gf gc
      CF CC fitF fitC aF aC d0 χ forest η K a readColumn readC inc) keep

def actualDirectFixedReferenceRout432 (lo hi:ℝ):
    ActualStationaryScalarTensor M :=
  actualFirstMeasuredRoutFromHardJet432 step.L (step.J-1) step.hL Jref
    cutF cutC η K a readColumn readC lo hi

def actualDirectFixedReferenceUf432 (lo hi:ℝ):ℝ :=
  actualFirstMeasuredUfFromHardJet432 step.L (step.J-1) step.hL Jref
    cutF cutC η K a readColumn readC inc lo hi

end Step17Source.Occupied.Marked.OlderReferenceFirst
