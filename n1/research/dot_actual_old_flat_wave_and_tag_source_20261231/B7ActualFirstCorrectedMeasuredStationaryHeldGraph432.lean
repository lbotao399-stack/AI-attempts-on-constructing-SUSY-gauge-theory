import B7ActualFirstVariableCorrectedHeldGraphLog432
import ActualFirstMeasuredStationaryFromProtectedTable432
/-! Actual first corrected variable-m Graph source with literal Author
measured stationary Gout from the one same actual protected reference
table and full uncut hard stationary jet. The table is indexed by exactly the actual copied Ubar converted
with A.cut, not raw z=0 nor frozen UF. The selected table is the true
physical reference roster (incl cutF+1 midpoint), not a newly fitted
independent table. Actual
physical Ustar is the original independent coarse repair and fixed in
the held raw draw. No change to physical source or native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedStationaryFirst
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


variable {P:Type}[Fintype P][Nonempty P][DecidableEq P]
local notation "UCOPY" => actualNativeFieldToPaper (N*2) A.cut A.Ubar
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=P)
  step hNM cutF (cutF+1) UCOPY)
variable (tree:ActualStationaryPaperTree (N*2))
variable (inc:ActualStationaryAxisIncidence M)

/-- No extra independently repaired coarse field: use exactly the
actual pair's Ustar. It is fixed in z because the literal A.repaired
coarse reference only uses U/gc/CC/fitC. The measured stationary source
takes the UNcentered Paper field and applies the original centered
coarse map ONCE inside the donor. -/
def actualCorrectedFirstMeasuredGout :
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let p := actualFirstCorrectedPair A step.L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest (0:A.used→ℝ)
  actualFirstMeasuredGoutFromProtectedTable432 step hNM (step.J-1)
    cutF cutC UCOPY T tree η K a readColumn readC inc
    (actualNativeFieldToPaper M cutC p.original.Ustar)

/-- Graph coefficient on the exact same corrected W/raw X as the
already registered variable Wick/contour and this measured fixed Gout. -/
def actualCorrectedFirstMeasuredHeldGraphBank (z:A.used→ℝ) :
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  actualFirstCorrectedVariableHeldGraphBank A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave
    (actualCorrectedFirstMeasuredGout A step hNM cutF cutC U gf gc CF CC fitF fitC
      aF aC d0 χ forest η K a readColumn readC T tree inc) z

/-- All finite graph keys are selected from this exact measured corrected
family at z0, not from an unrelated Gout or newly fitted field. -/
def actualCorrectedFirstMeasuredHeldGraphFamily
    (keep:∀i j,Finset ((actualCorrectedFirstMeasuredHeldGraphBank A step hNM
      cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
      readF readColumn readC wave T tree inc (0:A.used→ℝ)).Path i j)) :
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  actualCorrectedVariableHeldGraphFamily A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave
    (actualCorrectedFirstMeasuredGout A step hNM cutF cutC U gf gc CF CC fitF fitC
      aF aC d0 χ forest η K a readColumn readC T tree inc) keep

/-- The same actual protected table and same full stationary jet also
supply the original measured negative-log curvature tensor and complete
uf moment. This does NOT insert the compression log a second time. -/
def actualCorrectedFirstMeasuredRout (lo hi:ℝ):ActualStationaryScalarTensor M :=
  actualFirstMeasuredRoutFromProtectedTable432 step hNM (step.J-1)
    cutF cutC UCOPY T tree η K a readColumn readC lo hi

def actualCorrectedFirstMeasuredUf (lo hi:ℝ):ℝ :=
  actualFirstMeasuredUfFromProtectedTable432 step hNM (step.J-1)
    cutF cutC UCOPY T tree η K a readColumn readC inc lo hi

end Step17Source.Occupied.Marked.CorrectedStationaryFirst
