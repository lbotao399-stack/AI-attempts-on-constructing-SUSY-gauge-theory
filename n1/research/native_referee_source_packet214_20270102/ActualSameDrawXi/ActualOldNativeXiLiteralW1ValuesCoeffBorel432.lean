import ActualOldNativeXiLiteralW1Values432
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

theorem actualOldNativeXiLiteralW1ValuesCoeffBorel432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p0:ActualOldNativeHeldPair432 n m)
    (p:Z→ActualOldNativeHeldPair432 n m)
    (hX:Measurable (fun z=>(p z).Vcolumn))(hF:Measurable (fun z=>(p z).Vf))
    (hVs:Measurable (fun z=>(p z).Vstar))(hC:Measurable (fun z=>(p z).Ustar))
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hn p0 cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ):
    let W1:=actualOldNativeXiLiteralW1Values432 L hL hn p0 p cutF cutC η K a wave keep key out h
    (∀i q, Measurable (fun z=>W1.openCoeff z i q)) ∧
    (∀i j q, Measurable (fun z=>W1.pairCoeff z i j q)) ∧
    Measurable W1.scalar:=by
  intro W1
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
  let P:=actualOldNativeResolvedHeldFixedWick432 W Wt shape keep
  rcases actualOldNativeResolvedHeldFixedCoeffMeasurable432 W Wt shape keep hm with
    ⟨hplus,hJ,hminus,hP,hPc,hM0,hMc,hEp,hEh⟩
  have ho:=actualOldNativeFixedOpenPathMeasurable432 P.plus P.J P.Pc P.minus P.P P.Ep P.Eh hplus hJ hPc hminus hP hEp hEh
  have hc:=actualOldNativeFixedPairPathMeasurable432 P.plus P.J P.Pc P.minus P.P P.M0 P.Mc hplus hJ hPc hminus hP hM0 hMc
  refine ⟨?_,?_,measurable_const⟩
  · intro i q
    exact ho (key i) q.1 q.2
  · intro i j q
    exact hc (key i) j q
#print axioms actualOldNativeXiLiteralW1ValuesCoeffBorel432
end
end Step17Source.Occupied.Marked
