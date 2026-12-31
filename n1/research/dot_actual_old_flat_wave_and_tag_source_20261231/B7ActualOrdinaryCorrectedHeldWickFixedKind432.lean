import B7ActualCorrectedHeldNativePairAndRelativeRoster432
import ActualChronologicalPhysicalHeldChart432
import ActualOccupiedSharpOpenPathBank432
import B7ActualFirstCorrectedHeldRelativeSlotRegions432

/-! Actual ordinary (not hard-two) selected held raw reconstruction
and corrected physical pair/first client. This is fixed-kind existing
ordinary sharp bank only; the actual variable-history free coefficients
must be used in the final variable schedule. No native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedOrdinary
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.CorrectedPair
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
open Paper.ActualAuthorGeneratedExteriorRead432 Matrix
open Step17Source.Occupied.Marked.CorrectedVariableAssembly
open XuGap.ActualWickOrderedRecords851 OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix

variable {N M : ℕ+} {Read FineCell CoarseCell I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩

/-- Actual ordinary selected windows/row bank, same reconstruction as
literal ActualChronologicalPhysicalHeldChart; no Q_h or MID. -/
structure ActualOrdinaryHeldPhysicalCoordinates (N:ℕ+)(I R:Type)
    [Fintype I][DecidableEq I][Fintype R] where
  w:Windows I (Link N.val×Fin 3)
  rows:Rows (Link N.val×Fin 3) R
  used:Finset I
  Ubar UF:Config N.val
  frozen:Link N.val→Bool
  unused:I→ℝ
  y:ℝ
  hy:0<y
  cut:Paper.Lattice N

namespace ActualOrdinaryHeldPhysicalCoordinates
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)

def Q:Matrix A.used A.used ℝ :=
  actualHeldLocalPrecision A.w A.rows A.used A.y

def rawNative (z:A.used→ℝ):Config N.val :=
  actualHeldNativeField A.w A.rows (Real.sqrt A.y)⁻¹ A.Ubar A.UF A.frozen
    (actualHeldCompletion A.used z A.unused)

theorem Q_source (hC:(A.w.cov A.rows).PosDef):
    let C:=(actualUsedCoordinateWindow A.w A.used).cov A.rows
    C.PosDef ∧ A.Q.PosDef ∧ (A.y•A.Q)*C=1 :=
  actualHeldLocalPrecision_supply A.w A.rows A.used A.y A.hy hC

def correctedPair
    (L:ℕ)(U:Config M.val)
    (gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (z:A.used→ℝ) : ActualCorrectedHeldNativePair N.val M.val :=
  actualCorrectedHeldNativeRepairPair L (A.rawNative z) U gf gc
    CF CC (fitF z) fitC aF aC d0 χ forest

/-- GinW is the original incoming stationary graph on THIS W in the
corrected common-frame reference, evaluated at the same z; the source
does not identify it with the old incompatible V_f graph or construct
its full variable-history coefficients. Physical incoming P1 is rebuilt
on Vstar with its own true read, not the compatible P0(W). -/
def wickCorrectedFixedKind
    (Wsize L:ℕ)(hW:0<Wsize)(hL:0<L)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (GinW:Config N.val→ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (wave:ℂ)(z:A.used→ℝ):ActualPhysicalWickPrimitiveBank N M Read :=
  let p := A.correctedPair L U gf gc CF CC fitF fitC aF aC d0 χ forest z
  let fm := fun V => actualCenteredFineField N L A.cut (actualNativeFieldToPaper N A.cut V)
  let fc := actualCenteredFineCut N L A.cut
  let cm := actualCenteredCoarseField M cutC
    (actualNativeFieldToPaper M cutC p.original.Ustar)
  let fr := fun r => r ∘ actualCenteredFineRead N L A.cut
  let raw := actualOrdinarySharpPhysicalWickPrimitives Wsize L hW hL
    (fm p.W) (fm p.original.Vcolumn) cm fc (actualCenteredCoarseCut M L cutC)
    η K a (fr readW) (fr readX)
    (readC ∘ actualCenteredCoarseRead M L cutC) (GinW p.W) wave
  let P1 := actualOrdinaryColorP Wsize hW (fm p.original.Vstar) fc
    η K a (fr readVs)
  {raw with P := P1, Pc := ActualCountableColorPath.one.add (P1.scale (-1))}

/-- The literal ordinary comparison prior is already in the original
author Slot order. Append the exact same old local bank on true
potential sites from this actual raw/reference forest, once. -/
def relativeSlotRegions
    (L:ℕ)(U:Config M.val)
    (gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (S:Finset (Link N.val))
    (prior:List (List (PhysicalComparisonTerm (Slot N)))) (z:A.used→ℝ) :
    List (List (PhysicalComparisonTerm (Slot N))) :=
  let p := A.correctedPair L U gf gc CF CC fitF fitC aF aC d0 χ forest z
  prior ++ (actualRelativeSelectedSites forest S).toList.map
    (fun x => (actualRelativeBankFromHeldForest A.cut (A.rawNative z)
      p.original.Vstar forest x).map (actualRelativePhysicalSlotTerm N))

end ActualOrdinaryHeldPhysicalCoordinates
end Step17Source.Occupied.Marked.CorrectedOrdinary
