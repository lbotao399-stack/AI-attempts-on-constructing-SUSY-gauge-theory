import ActualOccupiedHeldPhysicalRepairPair432
import ActualFirstHeldPhysicalCoordinatesCore432
import ActualOccupiedSharpOpenPathBank432

/-! Direct actual first selected held Q/U/primitive coefficient source.
The fine gauge law remains literal physical hard-two raw U. Its used
Gaussian precision is derived from the original full Windows, and
the same a=mean+gZ reconstructs every raw physical read. Only the
auxiliary occupied fields are repaired/clipped. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read FineCell CoarseCell I R:Type}
  [Fintype I][DecidableEq I][Fintype R]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

namespace ActualFirstHeldPhysicalCoordinates
variable (A:ActualFirstHeldPhysicalCoordinates N I R)

/-- Literal raw physical fine reference repair before Q_h; raw
MID clipping and actual output repair. Site frame, fits and auxiliary forest are the same actual
instruction/key records held in this selected component law. -/
def repaired
    (L:ℕ)(cutF:Paper.Lattice N)(U:Config M.val)
    (gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (z:A.used→ℝ):ActualHeldNativePair N.val M.val:=
  let UfineStar:=actualOccupiedReferenceField (A.rawNative z) gf CF aF (fitF z)
  let Vs:=sourceConfig N cutF (Paper.fermionLinks
    (actualNativeFieldToPaper (N*2) A.cut UfineStar))
  let Us:=actualOccupiedReferenceField U gc CC aC fitC
  let Vraw:=A.rawMID cutF z
  let Vfref:=repairedFine L Us Vs (actualAuxiliaryUndoFrame Vs forest) d0 χ
  let Vfraw:=repairedFine L Us Vraw (actualAuxiliaryUndoFrame Vraw forest) d0 χ
  -- Literal Integrand §1: v0/P at compatible reference clip Vfref,
  -- auxiliary S on raw-tree clip Vfraw. Vstar=Q_h UfineStar, not a
  -- second independent MID reference repair.
  ⟨Vs,Us,Vfref,Vfraw⟩

/-- Direct first physical countable path matrices on standard
centered cell coordinates with the actual translated cuts.
Every numerical entry is computed from this same repaired physical
chart. Raw physical mark coefficients continue to use A.rawFine z.
The complete local read including repair/tree/negative tests must
be retained in readF/readColumn/readC. -/
def firstWick
    (L:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)(z:A.used→ℝ):
    ActualPhysicalWickPrimitiveBank N M Read:=
  let pair:=A.repaired L cutF U gf gc CF CC fitF fitC aF aC d0 χ forest z
  actualFirstSharpPhysicalWickPrimitives L hL
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.Vf))
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.Vcolumn))
    (actualCenteredCoarseField M cutC (actualNativeFieldToPaper M cutC pair.Ustar))
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M cutC) η K a
    (readF ∘ actualCenteredFineRead N L cutF)
    (readColumn ∘ actualCenteredFineRead N L cutF)
    (readC ∘ actualCenteredCoarseRead M cutC) wave

end ActualFirstHeldPhysicalCoordinates
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualFirstHeldPhysicalCoordinates.Q_source
