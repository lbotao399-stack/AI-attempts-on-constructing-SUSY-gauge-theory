import ActualFirstSelectedHeldWickSource432
import B7ActualCorrectedHeldNativePairAndRelativeRoster432

/-! Corrected actual FIRST selected physical hard-two retained source.
Do not independently repair a MID field: preserve A.repaired exactly,
including Vstar = Q_h(repaired raw fine), actual rawMID and same used
Gaussian. Only replace compatible Vf by W in the numerical Wick
reference. The raw Vcolumn/S remains the same actual old column.
Fixed-kind existing firstWick client; variable-m consumer may use the
same corrected pair/relative roster with its actual variable primitives.
Source-only, no actual chart population or native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedPair
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
open Matrix
open scoped BigOperators Matrix

variable {N M : ℕ+} {Read FineCell CoarseCell I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩

variable (A : ActualFirstHeldPhysicalCoordinates N I R)

def actualFirstCorrectedPair
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (z:A.used→ℝ):
    ActualCorrectedHeldNativePair N.val M.val :=
  let old := A.repaired L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
  let Vraw := A.rawMID cutF z
  let F := actualAuxiliaryCommonForest forest
  ⟨old,
    commonFine L old.Ustar Vraw old.Vstar F d0 χ,
    relTree Vraw old.Vstar F⟩

/-- Both corrected W and unchanged raw Vcolumn come from the same
actual stored first physical retained pair and identical tree. -/
theorem actualFirstCorrectedPair_identity
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (z:A.used→ℝ):
    let P := actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC
      aF aC d0 χ forest z
    P.W = gaugeFrame P.relative P.original.Vf ∧
      P.original.Vcolumn =
        rawColumn L P.original.Ustar (A.rawMID cutF z)
          (actualAuxiliaryCommonForest forest) d0 χ := by
  constructor <;> rfl

theorem actualFirstCorrectedPairLinkCap
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)
    (hχ:∀s,0≤χ s∧χ s≤1)(forest:ActualAuxiliaryForestPaths N.val)
    (z:A.used→ℝ)(l:Link N.val):
    let P := actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC
      aF aC d0 χ forest z
    XuGap.ActualNativeQuaternionChord851.chord
      (P.W l * (P.original.Vcolumn l)⁻¹) ≤ 4*d0 := by
  let old := A.repaired L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
  exact actualCommonTreeLinkCap L old.Ustar (A.rawMID cutF z) old.Vstar
    (actualAuxiliaryCommonForest forest) d0 hd χ hχ l

/-- Exact same existing first fixed-kind countable-path client,
but on the ACTUAL corrected common-frame compatible field W,
not the historical mismatched Vf. No change to physical rawFine
or rawMID or to the original used coordinates/precision. Full
readF/readColumn/readVs/readC must now include actual enlarged relative
tree/repair tests before source population. -/
def firstWickCorrected
    (L:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readF readColumn readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)(z:A.used→ℝ):
    ActualPhysicalWickPrimitiveBank N M Read :=
  let pair := actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest z
  let raw := actualFirstSharpPhysicalWickPrimitives L hL
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.W))
    (actualCenteredFineField N L cutF
      (actualNativeFieldToPaper N cutF pair.original.Vcolumn))
    (actualCenteredCoarseField M cutC
      (actualNativeFieldToPaper M cutC pair.original.Ustar))
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M L cutC) η K a
    (readF ∘ actualCenteredFineRead N L cutF)
    (readColumn ∘ actualCenteredFineRead N L cutF)
    (readC ∘ actualCenteredCoarseRead M L cutC) wave
  let P1 := actualFirstColorP
    (actualCenteredFineField N L cutF
      (actualNativeFieldToPaper N cutF pair.original.Vstar))
    (actualCenteredFineCut N L cutF) a
    (readVs ∘ actualCenteredFineRead N L cutF)
  {raw with P := P1, Pc := ActualCountableColorPath.one.add (P1.scale (-1))}

/-- Exact actual additional relative comparison bank at the SAME
first retained MID argument and physical independently repaired
Q_h(UfineStar) from this genuine held pair. S records the actual
chosen possible changed-link support; no arbitrary nonidentity cut.
prior is the ORIGINAL single-lattice Vf→Vstar ordered comparison
list, before this additional exact onsite gauge factor. -/
def firstRelativeSymbol
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (S:Finset (Link N.val))
    (prior:List (List (PhysicalComparisonTerm (Paper.Component N))))
    (z:A.used→ℝ) :
    ActualComparisonExterior (Paper.Component N) :=
  let pair := actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest z
  actualRelativeHeldForestSymbol cutF (A.rawMID cutF z)
    pair.original.Vstar forest S prior

end Step17Source.Occupied.Marked.CorrectedFirst
#print axioms Step17Source.Occupied.Marked.CorrectedFirst.actualFirstCorrectedPair_identity
#print axioms Step17Source.Occupied.Marked.CorrectedFirst.actualFirstCorrectedPairLinkCap
