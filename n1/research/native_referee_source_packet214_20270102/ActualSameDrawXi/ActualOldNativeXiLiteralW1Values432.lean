import ActualOldNativeXiLiteralW1Observer432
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


variable {Z:Type}
variable [LinearOrder (SignedSlot (Slot m))]

/-- Exact underlying original W1 record for the selected-assignment
physical pre-sum. No hidden scalar: actual ratio/owner supplied separately.
Same primitive keep and same path shape as literal W1 observable. -/
abbrev actualOldNativeXiLiteralW1Values432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)
    (p:Z→ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ):=
  let W:=actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave
  let Wt:=fun z=>actualOldNativeXiLiteralW1Bank432 L hL hn (p z) cutF cutC η K a wave
  let shape:=fun z=>actualOldNativeXiLiteralW1Shape432 L hL hn p0 (p z) cutF cutC η K a wave
  actualOldNativeResolvedHeldFixedW1_432 W Wt shape keep key out h (fun _=>1)

theorem actualOldNativeXiLiteralW1ValuesScalar432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)
    (p:Z→ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)(z:Z):
    (actualOldNativeXiLiteralW1Values432 L hL hn p0 p cutF cutC η K a wave keep key out h).scalar z=1:=rfl

theorem actualOldNativeXiLiteralW1ValuesObserver432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)
    (p:Z→ActualOldNativeHeldPair432 n m)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)(rare:Z→Prop)(z:Z):
    let W:=actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave
    let Wt:=fun z=>actualOldNativeXiLiteralW1Bank432 L hL hn (p z) cutF cutC η K a wave
    let shape:=fun z=>actualOldNativeXiLiteralW1Shape432 L hL hn p0 (p z) cutF cutC η K a wave
    let P:=actualOldNativeResolvedHeldFixedWick432 W Wt shape keep
    let O:=actualOldNativeFixedOpenPath432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh
    let C:=actualOldNativeFixedPairPath432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc
    letI : ∀i:Fin Nslot,Fintype (ActualOldNativeOpenOccurrence432 key O i):=fun i=>by
      letI:∀o:SignedSlot (Slot m),Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
      infer_instance
    letI : ∀i:Fin Nslot,∀j:ActualSlots (Slot n),Fintype (ActualOldNativePairOccurrence432 key C i j):=
      fun i j=>C.shape.finite (key i) j
    actualClippedWickValue (actualOldNativeXiLiteralW1Values432 L hL hn p0 p cutF cutC η K a wave keep key out h) rare z=
      actualOldNativeXiLiteralW1Observer432 L hL hn p0 p cutF cutC η K a wave keep key out h rare z:=rfl

#print axioms actualOldNativeXiLiteralW1Values432
#print axioms actualOldNativeXiLiteralW1ValuesScalar432
#print axioms actualOldNativeXiLiteralW1ValuesObserver432
end
end Step17Source.Occupied.Marked
