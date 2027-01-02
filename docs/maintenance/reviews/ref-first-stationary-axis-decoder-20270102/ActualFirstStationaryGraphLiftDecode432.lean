import ActualFirstStationarySignedAxisDecode432
import ActualOccupiedCountableColourPath432
import ActualOccupiedRegularBandSymbolAndPath432

/-! Explicit counterpart to the missing original stationary
axis/lift key source. Ordered selected hit indices and actual
integer endpoint lift, complete based loop and endpoint reads.
This is not asserted definitionally equal to absent aliases. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualStationarySignedAxialIncidence432
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable (N:ℕ+)(k:ℕ)

/-- Actual measured argument as original lifted stored link.
lower is the actual unique finite centered interval's lower
coordinate (not changed at chart evaluation). -/
abbrev FirstStationaryLiftArgument432:= (Fin 4→ℤ)×Fin 4

structure FirstStationaryLiftDecodeKey432 (endpoint:List Step)(lower:ℤ) where
  arg:Fin k→FirstStationaryLiftArgument432
  selectHit:∀q:Fin k,Fin (firstStationaryAxisHits432
    (arg q).1 (arg q).2 N.val lower).length

def firstStationarySelectedHit432 (endpoint:List Step)(lower:ℤ)
    (p:FirstStationaryLiftDecodeKey432 N k endpoint lower)(q:Fin k):FirstStationaryBasedHit432:=
  (firstStationaryAxisHits432 (p.arg q).1 (p.arg q).2 N.val lower).get (p.selectHit q)

/-- Use the actual original signed Paper transport of the
full based loop, not the trace of an isolated plaquette at
another root. One exact real Pauli component and sign. -/
def firstStationaryBasedPaper432 (U:Paper.GaugeField N)(root:Paper.Lattice N)
    (h:FirstStationaryBasedHit432)(c:Fin 3):ℂ:=
  (h.sign:ℂ)*((-(1/2:ℝ)*
    (Matrix.trace ((Complex.I • Paper.pauli c)*
      (actualOccupiedPaperTransport U root (firstStationaryBasedLoop432 N.val h)).val)).re):ℂ)

/-- Same measured fixed color tensor applied to actual ordered
selected curvature slots then actual endpoint transport.
The true tensor must be measured on same complete lifted group
with AP removed once before differentiation. -/
def firstStationaryLiftGraphValue432 (U:Paper.GaugeField N)(root:Paper.Lattice N)
    (endpoint:List Step)(lower:ℤ)(p:FirstStationaryLiftDecodeKey432 N k endpoint lower)
    (B:(Fin k→FirstStationaryLiftArgument432)→(Fin k→Fin 3)→ActualColorBlock):ActualColorBlock:=
  (∑c:Fin k→Fin 3,(∏q:Fin k,firstStationaryBasedPaper432 N U root
     (firstStationarySelectedHit432 N k endpoint lower p q) (c q)) • B p.arg c)*
    Paper.adjoint (actualOccupiedPaperTransport U root endpoint)

/-- Original read map supplied by actual corrected physical
producer; each repeated selected hit keeps its original path. -/
def firstStationaryLiftFullReads432 {Read:Type}
    (r:(Paper.Lattice N×Fin 4)→List Read)(root:Paper.Lattice N)
    (endpoint:List Step)(lower:ℤ)(p:FirstStationaryLiftDecodeKey432 N k endpoint lower):List Read:=
  (actualOccupiedPaperReadList root endpoint).flatMap r++
    ((List.ofFn fun q:Fin k=>actualOccupiedPaperReadList root
      (firstStationaryBasedLoop432 N.val (firstStationarySelectedHit432 N k endpoint lower p q))).flatten).flatMap r

end Step17Source.Occupied.Marked
