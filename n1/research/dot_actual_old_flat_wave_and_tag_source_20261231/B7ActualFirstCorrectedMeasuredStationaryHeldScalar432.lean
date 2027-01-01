import B7ActualFirstCorrectedMeasuredStationaryHeldGraph432
import ActualHeldStationaryScalarRole432
/-! Actual first positive stationary scalar on the same corrected
selected chart. R,Jcl are evaluated on the one actual Ustar; true
relative contour Log is the corrected W/raw X bank; full nonlinear
raw Scl is the original registered physical source (not supplied here).
One measured uf, no β, no duplicate log/flat scalar, and Iin=0 only
for this first hard-two retained history. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedScalarFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.Marked.CorrectedStationaryFirst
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


variable {P:Type}[Fintype P][Nonempty P][DecidableEq P]
local notation "UCOPY" => actualNativeFieldToPaper (N*2) A.cut A.Ubar
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=P)
  step hNM cutF (cutF+1) UCOPY)
variable (tree:ActualStationaryPaperTree (N*2))
variable (inc:ActualStationaryAxisIncidence M)


variable (σ:ℝ)(lo hi:ℝ)
variable (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
variable (keepJ:Finset (ActualFirstStationaryUnitRootKey M))
local notation "USTAR" =>
  (actualFirstCorrectedPair A step.L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest (0:A.used→ℝ)).original.Ustar
local notation "UCOARSE" =>
  actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC USTAR)
local notation "MEASUREDR" =>
  actualCorrectedFirstMeasuredRout A step hNM cutF cutC η K a readColumn readC T tree lo hi

/-- The already fixed fitted scalar R2 is evaluated on exactly the
same repaired and centered coarse field as the measured Gout. The
root slot uses original cutC exactly as the existing cumulative scalar
client, not a second centered cut.
The complete measured tensor is independent of finite current keep. -/
def actualCorrectedFirstHeldR :
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  let r := actualStationaryScalarAveragedRBank inc MEASUREDR UCOARSE
    cutC step.L a keepR
  ⟨r,fun _=>r.coef⟩

/-- Literal first HARD-TWO gauge history before the one current
ordinary step: the donor's actual hard initial split, then [step].
This list is NOT the old Wilson initial history. sigma is the actual
original selected unit curvature metric parameter. -/
def actualCorrectedFirstHeldJcl :
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  let j := actualStationaryScalarAveragedJBank [step] σ UCOARSE
    cutC step.L a keepJ
  ⟨j,fun _=>j.coef⟩

local notation "CLOG" => actualFirstCorrectedVariableHeldContour A step.L
  (step.J-1) step.hL cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest
  η K a readF readColumn readC wave

/-- Exact original positive scalar role R−uf Jcl + Log + uf Scl.
Scl is the actual full nonlinear raw physical unit action in the
same selected source (not a quadratic replacement, nor Ustar). Its
actual source/guard/owner receipt is separate. -/
def actualCorrectedFirstHeldPositiveScalar
    (keepLog:Finset (ActualPhysicalContourRootKey (CLOG (0:A.used→ℝ))))
    (Scl:ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M)) :
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  let r := actualCorrectedFirstHeldR A step hNM cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readColumn readC T tree inc lo hi keepR
  let j := actualCorrectedFirstHeldJcl A step cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest a σ keepJ
  let log := actualFirstCorrectedVariableHeldCompressionLogFamily A step.L
    (step.J-1) step.hL cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest
    η K a readF readColumn readC wave lo hi keepLog
  let uf := actualCorrectedFirstMeasuredUf A step hNM cutF cutC η K a
    readColumn readC T tree inc lo hi
  actualFirstHeldStationaryPositiveScalar432 r j log Scl (uf:ℂ)

end Step17Source.Occupied.Marked.CorrectedScalarFirst
