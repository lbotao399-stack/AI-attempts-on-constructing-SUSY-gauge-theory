import B7ActualFirstVariableCorrectedHeldWick432

/-! Corrected actual first variable m Graph and compression-log families.
Same selected raw Z, one common pair W/X/physical P1 and same raw kept lists,
stationary Iout/coupling separate. Existing finite family and scalar clients
unchanged; no measured source/guard or native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedFirst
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
variable (L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
variable (fitC:CoarseCell→Site M.val→SU2)
variable (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
variable (η K a:ℝ)(readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)

local notation "PPAIR" z => actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
local notation "FINEMAP" U => actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF U)
local notation "COARSEMAP" U => actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC U)
local notation "fc" => actualCenteredFineCut N L cutF
local notation "cc" => actualCenteredCoarseCut M cutC
local notation "rf" => (readF ∘ actualCenteredFineRead N L cutF)
local notation "rc" => (readColumn ∘ actualCenteredFineRead N L cutF)
local notation "ro" => (readC ∘ actualCenteredCoarseRead M cutC)
local notation "z0" => (0:A.used→ℝ)

def actualFirstCorrectedVariableHeldGraphBank
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:A.used→ℝ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let p:=PPAIR z
  actualFirstVariableCorrectedGraph L m hL (FINEMAP p.W) (FINEMAP p.original.Vcolumn) (COARSEMAP p.original.Ustar)
    fc cc η K a rf rc ro Gout wave

def actualFirstCorrectedVariableHeldContour (z:A.used→ℝ):ActualRootContourPathFamily (SpinCompression N M) Read:=
  let p:=PPAIR z
  actualFirstVariableCorrectedContour L m hL (FINEMAP p.W) (FINEMAP p.original.Vcolumn) (COARSEMAP p.original.Ustar)
    fc cc η K a rf rc ro wave

def actualFirstCorrectedVariableFlatContour:ActualRootContourPathFamily (SpinCompression N M) Read:=
  actualFirstVariableCorrectedContour L m hL (fun _=>1) (fun _=>1) (fun _=>1)
    fc cc η K a rf rc ro 0

local notation "GRAPHBANK" gout => actualFirstCorrectedVariableHeldGraphBank A L m hL cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readF readColumn readC wave gout
local notation "CONTOURBANK" => actualFirstCorrectedVariableHeldContour A L m hL cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readF readColumn readC wave
local notation "C0" => actualFirstCorrectedVariableFlatContour (N:=N)(M:=M) L m hL cutF cutC η K a readF readColumn readC

def actualFirstCorrectedVariableHeldGraphFamily
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
    (keep:∀i j,Finset (((GRAPHBANK Gout) z0).Path i j)):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M):=
  actualPhysicalHeldFamily (GRAPHBANK Gout) z0
    ⟨fun _ _ _=>Equiv.refl _,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl⟩
    (actualCoarseCenteredSlot cutC) (actualCoarseCenteredSlot cutC) keep

def actualFirstCorrectedVariableHeldCompressionLogFinite (lo hi:ℝ)
    (keep:Finset (ActualPhysicalContourRootKey (CONTOURBANK z0)))(z:A.used→ℝ):
    PathMatrix (Slot M) (Slot M):=
  actualPhysicalContourScalarFiniteBank (CONTOURBANK z) C0 (fun _=>Equiv.refl _)
    L cutC lo hi keep

def actualFirstCorrectedVariableHeldCompressionLogFamily (lo hi:ℝ)
    (keep:Finset (ActualPhysicalContourRootKey (CONTOURBANK z0))):
    ActualHeldPathFamily (A.used→ℝ) (Slot M) (Slot M) where
  shape:=actualFirstCorrectedVariableHeldCompressionLogFinite A L m hL cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readF readColumn readC wave lo hi keep z0
  coeff z i j p:=(actualFirstCorrectedVariableHeldCompressionLogFinite A L m hL cutF cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readF readColumn readC wave lo hi keep z).coef i j p

/- Existing actualHeldScalarSum remains the scalar-ledger client. -/

end Step17Source.Occupied.Marked.CorrectedVariableFirst
