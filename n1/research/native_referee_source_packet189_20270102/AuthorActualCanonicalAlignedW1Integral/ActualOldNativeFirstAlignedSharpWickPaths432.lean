import ActualOldNativeFirstAlignedSharpBankCore432
/-! Original exact first sharp open-end path bank. Subtract full flat
factorized product at its physical lift before taking abs, then add the
same original free cell end Fourier path once. Separate P1 unaffected.
No assertion of sharp row norm without actual uniform estimates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativeFirstAlignedSharpWickPaths432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (p:ActualOldNativeHeldPair432 n m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF readVs:Link n→List Read)(readC:Link m→List Read)(z:ℂ):ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  let raw:=actualOldNativeFirstAlignedPrimitivePaths432 L hL hn p cutF cutC η K a readX readF readVs readC z
  let zero:ActualOldNativeHeldPair432 n m:=⟨fun _=>1,fun _=>1,fun _=>1,fun _=>1⟩
  let flat:=actualOldNativeFirstAlignedPrimitivePaths432 L hL hn zero cutF cutC η K a readX readF readVs readC 0
  let hs:=actualOldNativeFirstPrimitiveShape432 L hL hn p zero cutF cutC η K a readX readF readVs readC z 0
  actualOldNativeReplaceSharpEndBank432 L hL hn raw flat hs p.Vcolumn cutF readX a
/-- Actual SHARP original first path shapes for all nine banks across
two actual held repaired native fields, same lift/read/weight with
variable numerical path coefficients, no assumed identical Wick read. -/
def actualOldNativeFirstAlignedSharpShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (p q:ActualOldNativeHeldPair432 n m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)
    (readX readF readVs:Link n→List Read)(readC:Link m→List Read)(z w:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeFirstAlignedSharpWickPaths432 L hL hn p cutF cutC η K a readX readF readVs readC z)
      (actualOldNativeFirstAlignedSharpWickPaths432 L hL hn q cutF cutC η K a readX readF readVs readC w):=by
  let zero:ActualOldNativeHeldPair432 n m:=⟨fun _=>1,fun _=>1,fun _=>1,fun _=>1⟩
  let h:=actualOldNativeFirstPrimitiveShape432 L hL hn p q cutF cutC η K a readX readF readVs readC z w
  let hp:=actualOldNativeFirstPrimitiveShape432 L hL hn p zero cutF cutC η K a readX readF readVs readC z 0
  let hq:=actualOldNativeFirstPrimitiveShape432 L hL hn q zero cutF cutC η K a readX readF readVs readC w 0
  exact actualOldNativeReplaceSharpEndShape432 L hL hn h hp hq p.Vcolumn q.Vcolumn cutF readX a
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedSharpWickPaths432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFirstAlignedSharpShape432
