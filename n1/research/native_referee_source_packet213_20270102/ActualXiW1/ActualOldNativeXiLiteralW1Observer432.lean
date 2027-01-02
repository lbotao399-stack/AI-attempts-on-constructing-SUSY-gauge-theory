import ActualOldNativeXiLiteralW1Shape432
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


variable {Z:Type}[MeasurableSpace Z]
variable [LinearOrder (SignedSlot (Slot m))]

/-- Literal original finite keep W1 observer at the same four role
physical pair. Shape is fixed before the variable raw field/draw;
scalar is exactly one as in the original owner integral (actual
determinant/ratio is supplied once in that integral, not here). -/
abbrev actualOldNativeXiLiteralW1Observer432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)
    (p:Z→ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)(rare:Z→Prop):Z→ℂ:=
  let W:=actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave
  let Wt:=fun z=>actualOldNativeXiLiteralW1Bank432 L hL hn (p z) cutF cutC η K a wave
  let shape:=fun z=>actualOldNativeXiLiteralW1Shape432 L hL hn p0 (p z) cutF cutC η K a wave
  let P:=actualOldNativeResolvedHeldFixedWick432 W Wt shape keep
  actualOldNativeFixedPathObservable432 key
    (actualOldNativeFixedOpenPath432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh)
    (actualOldNativeFixedPairPath432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc)
    out h (fun _=>1) rare

theorem actualOldNativeXiLiteralW1ObserverBorel432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)
    (p:Z→ActualOldNativeHeldPair432 n m)
    (hX:Measurable (fun z=>(p z).Vcolumn))(hF:Measurable (fun z=>(p z).Vf))
    (hVs:Measurable (fun z=>(p z).Vstar))(hC:Measurable (fun z=>(p z).Ustar))
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)(rare:Z→Prop)
    (hRare:MeasurableSet {z:Z|rare z}):
    Measurable (actualOldNativeXiLiteralW1Observer432 L hL hn p0 p cutF cutC η K a wave keep key out h rare):=by
  let W:=actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave
  let Wt:=fun z=>actualOldNativeXiLiteralW1Bank432 L hL hn (p z) cutF cutC η K a wave
  let shape:=fun z=>actualOldNativeXiLiteralW1Shape432 L hL hn p0 (p z) cutF cutC η K a wave
  have hm:ActualOldNativePrimitiveCoeffMeasurable432 W Wt shape:=
    actualOldNativeFirstPhysicalSharpCoeffMeasurable432 L hL hn cutF cutC η K a
      (fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.column e):ActualOldCorrectedPhysicalRead432 n m)]) (fun e:Link n=>[(Sum.inr e:ActualOldCorrectedPhysicalRead432 n m)])
      (fun e:Link n=>[(Sum.inl (ActualOldPhysicalRead432.incoming e):ActualOldCorrectedPhysicalRead432 n m)]) (fun e:Link m=>[(Sum.inl (ActualOldPhysicalRead432.coarse e):ActualOldCorrectedPhysicalRead432 n m)])
      p0.Vcolumn p0.Vf p0.Vstar p0.Ustar
      (fun z=>(p z).Vcolumn) (fun z=>(p z).Vf) (fun z=>(p z).Vstar) (fun z=>(p z).Ustar)
      hX hF hVs hC wave wave
  exact actualOldNativeResolvedHeldFixedObservableMeasurable432 W Wt shape keep key out h rare hm hRare

#print axioms actualOldNativeXiLiteralW1ObserverBorel432
end
end Step17Source.Occupied.Marked
