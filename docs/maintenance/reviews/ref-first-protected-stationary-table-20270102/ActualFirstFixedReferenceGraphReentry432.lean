import B7ActualFirstCorrectedMeasuredStationaryHeldGraph432
import ActualFirstFlatProtectedFrameBase432

/-!
Source-only first stationary reference intake.  The physical selected
measured table is NOT an input to the fixed stationary G/I construction.
This wrapper enforces the canonical full translated patch and zero flat
frame record, then uses the existing exact graph/log producer on the
same physical corrected pair.  The literal canonical Tflat constructor
and its original stationary gauge-force correspondence are separate
source obligations; no native elaboration or physical score asserted.
-/
noncomputable section
namespace Step17Source.Occupied.Marked.FixedReferenceFirst
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualRepairReferenceCell851
open OriginalActualCompletePathMatrix948

def fixedRefRadius432 (step:ActualOrdinaryHistoryStep):ℕ :=
  (step.J+3)*step.L

abbrev FixedRefIndex432 (step:ActualOrdinaryHistoryStep) :=
  Fin 4 → Fin (2*fixedRefRadius432 step+1)

def fixedRefLift432 (step:ActualOrdinaryHistoryStep)
    (i:FixedRefIndex432 step):LiftVector :=
  fun μ => ((i μ).val:ℤ) - (fixedRefRadius432 step:ℤ)

def fixedRefRoot432 (step:ActualOrdinaryHistoryStep):FixedRefIndex432 step :=
  fun _ => ⟨fixedRefRadius432 step, by unfold fixedRefRadius432; omega⟩

variable {N M:ℕ+} {Read FineCell CoarseCell I R:Type}
 [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)

/-- Literal original allowed complete patch, at the identity
stationary reference.  No arbitrary extra/missing or repeated
lift.  The existing table's memberLift then uniquely determines
every true ordered connector outcome.  For another original
chosen allowed patch, use its literal fixed index and lift
rather than this particular permitted rectangular choice. -/
structure ActualFixedStationaryReferenceTable432 where
  table:ActualFirstProtectedReferenceTable432 N M
    (I:=FixedRefIndex432 step) step hNM cutF (cutF+1)
    (Paper.trivialField (N*2))
  lift_eq:∀h b,(table.data h b).lift=fixedRefLift432 step
  root_eq:∀h b,(table.data h b).r0=fixedRefRoot432 step
  flatL:∀h b,(table.data h b).zL=0
  flatR:∀h b,(table.data h b).zR=0

variable (Ref:ActualFixedStationaryReferenceTable432 (N:=N)(M:=M) step hNM cutF)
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

/-- Evaluate the deterministic original stationary reference Gout
on this physical pair's actual independently repaired Ustar,
centered ONCE in the inherited measured producer.  The selected
A.Ubar is not supplied as the stationary table input. -/
def actualFixedFirstReferenceGout432 :
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let p := actualFirstCorrectedPair A step.L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest (0:A.used→ℝ)
  actualFirstMeasuredGoutFromProtectedTable432 step hNM (step.J-1)
    cutF cutC (Paper.trivialField (N*2)) Ref.table tree η K a
    readColumn readC inc (actualNativeFieldToPaper M cutC p.original.Ustar)

def actualFixedFirstReferenceGraphBank432 (z:A.used→ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  actualFirstCorrectedVariableHeldGraphBank A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave
    (actualFixedFirstReferenceGout432 step hNM cutF cutC Ref tree A U gf gc
      CF CC fitF fitC aF aC d0 χ forest η K a readColumn readC inc) z

/-- Numerical finite graph alternative is the fixed actual reference
bank, not an arbitrary separate selected-table Gout. Its path keep
remains a genuine fixed original subtype with complete reads. -/
def actualFixedFirstReferenceGraphFamily432
    (keep:∀ i j,Finset ((actualFixedFirstReferenceGraphBank432 step hNM
      cutF cutC Ref tree A U gf gc CF CC fitF fitC aF aC d0 χ forest
      η K a readF readColumn readC wave inc (0:A.used→ℝ)).Path i j)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) :=
  actualFirstCorrectedVariableHeldGraphFamily A step.L (step.J-1) step.hL
    cutF cutC U gf gc CF CC fitF fitC aF aC d0 χ forest η K a
    readF readColumn readC wave
    (actualFixedFirstReferenceGout432 step hNM cutF cutC Ref tree A U gf gc
      CF CC fitF fitC aF aC d0 χ forest η K a readColumn readC inc) keep

/-- Same fixed reference source for the stationary rooted negative-log
tensor and uf, not the post-Wick compression log a second time. -/
def actualFixedFirstReferenceRout432 (lo hi:ℝ):
    ActualStationaryScalarTensor M :=
  actualFirstMeasuredRoutFromProtectedTable432 step hNM (step.J-1)
    cutF cutC (Paper.trivialField (N*2)) Ref.table tree η K a
    readColumn readC lo hi

def actualFixedFirstReferenceUf432 (lo hi:ℝ):ℝ :=
  actualFirstMeasuredUfFromProtectedTable432 step hNM (step.J-1)
    cutF cutC (Paper.trivialField (N*2)) Ref.table tree η K a
    readColumn readC inc lo hi

end Step17Source.Occupied.Marked.FixedReferenceFirst
