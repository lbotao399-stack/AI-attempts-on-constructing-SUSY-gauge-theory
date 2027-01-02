import ActualOldNativeFirstPhysicalFixedObserver432
import ActualOldNativeHeldPairCore432
import ActualOldPhysicalReadTokenCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Original seventh corrected physical read role, distinct aligned
P0 from raw-column S and incoming P1. The first six tokens are
literally the original restored physical token type. -/
abbrev ActualOldCorrectedPhysicalRead432 (n m:ℕ)[NeZero n][NeZero m]:Type:=
  ActualOldPhysicalRead432 n m ⊕ Link n

/-- Original first sharp physical bank: raw S/column on Vcolumn,
aligned P0 on Vf, independent incoming P1 on Vstar, coarse H on
Ustar. Actual four role token maps from original p189 source. -/
abbrev actualOldNativeXiLiteralW1Bank432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p:ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ):
    ActualOldNativePhysicalWickPrimitiveBank432 n m (ActualOldCorrectedPhysicalRead432 n m):=
  actualOldNativeFirstPhysicalSharp432 L hL hn cutF cutC η K a
    (fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.column e):ActualOldCorrectedPhysicalRead432 n m)]) (fun e:Link n=>[(Sum.inr e:ActualOldCorrectedPhysicalRead432 n m)])
    (fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.incoming e):ActualOldCorrectedPhysicalRead432 n m)]) (fun e:Link m=>[(Sum.inl (ActualOldPhysicalRead432.coarse e):ActualOldCorrectedPhysicalRead432 n m)])
    p.Vcolumn p.Vf p.Vstar p.Ustar wave

#print axioms actualOldNativeXiLiteralW1Bank432
end
end Step17Source.Occupied.Marked
