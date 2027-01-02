import ActualOldNativeXiLiteralW1Bank432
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


abbrev actualOldNativeXiLiteralW1Shape432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p q:ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ):
    ActualOldNativePrimitiveShape432
      (actualOldNativeXiLiteralW1Bank432 L hL hn p cutF cutC η K a wave)
      (actualOldNativeXiLiteralW1Bank432 L hL hn q cutF cutC η K a wave):=
  actualOldNativeFirstPhysicalSharpShape432 L hL hn cutF cutC η K a
    (fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.column e):ActualOldCorrectedPhysicalRead432 n m)]) (fun e:Link n=>[(Sum.inr e:ActualOldCorrectedPhysicalRead432 n m)])
    (fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.incoming e):ActualOldCorrectedPhysicalRead432 n m)]) (fun e:Link m=>[(Sum.inl (ActualOldPhysicalRead432.coarse e):ActualOldCorrectedPhysicalRead432 n m)])
    p.Vcolumn p.Vf p.Vstar p.Ustar q.Vcolumn q.Vf q.Vstar q.Ustar wave wave

#print axioms actualOldNativeXiLiteralW1Shape432
end
end Step17Source.Occupied.Marked
