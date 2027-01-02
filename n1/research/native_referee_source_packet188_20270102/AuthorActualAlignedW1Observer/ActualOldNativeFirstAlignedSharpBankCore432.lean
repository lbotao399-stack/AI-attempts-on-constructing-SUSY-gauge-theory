import ActualOldNativeFirstAlignedPrimitiveShapes432
import ActualOldNativeFirstAlignedSharpFreeCore432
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

def actualOldNativeReplaceSharpEndBank432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (raw flat:ActualOldNativePhysicalWickPrimitiveBank432 n m Read)
    (h:ActualOldNativePrimitiveShape432 raw flat)(U:Config n)(cutF:NativeSite n)
    (readX:Link n→List Read)(a:ℝ):ActualOldNativePhysicalWickPrimitiveBank432 n m Read:=
  let ep:=actualOldNativeGroupedEndDifference432 raw.Ep flat.Ep h.Ep.shape
    (fun i=>fineCenter L hL hn i.1) U readX a
  let eh:=actualOldNativeGroupedEndDifference432 raw.Eh flat.Eh h.Eh.shape Prod.fst U readX a
  ⟨raw.Pplus,raw.J,raw.Pminus,raw.P,raw.Pc,raw.M0,raw.Mc,
    (actualOldNativeFreeParticleEndBank432 1 L (by decide) hL hn U cutF readX a).add ep,
    (actualOldNativeFreeHoleEndBank432 1 L (by decide) hL hn U cutF readX a).add eh⟩

def actualOldNativeReplaceSharpEndShape432(L:ℕ)(hL:0<L)(hn:n=L*m)
    {raw raw' flat:ActualOldNativePhysicalWickPrimitiveBank432 n m Read}
    (h:ActualOldNativePrimitiveShape432 raw raw')
    (hp:ActualOldNativePrimitiveShape432 raw flat)(hq:ActualOldNativePrimitiveShape432 raw' flat)
    (U V:Config n)(cutF:NativeSite n)(readX:Link n→List Read)(a:ℝ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeReplaceSharpEndBank432 L hL hn raw flat hp U cutF readX a)
      (actualOldNativeReplaceSharpEndBank432 L hL hn raw' flat hq V cutF readX a):=
  ⟨h.plus,h.J,h.minus,h.P,h.Pc,h.M0,h.Mc,
    (actualOldNativeFreeParticleShape432 1 L (by decide) hL hn U V cutF readX a).add
      (actualOldNativeGroupedEndShape432 h.Ep hp.Ep.shape hq.Ep.shape (fun i=>fineCenter L hL hn i.1) U V readX a),
    (actualOldNativeFreeHoleShape432 1 L (by decide) hL hn U V cutF readX a).add
      (actualOldNativeGroupedEndShape432 h.Eh hp.Eh.shape hq.Eh.shape Prod.fst U V readX a)⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplaceSharpEndBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeReplaceSharpEndShape432
