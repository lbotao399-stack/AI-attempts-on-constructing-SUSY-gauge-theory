import ActualOldNativeXiLiteralW1Observer432
import ActualOldNativeXiPairMap432
import ActualOldNativeOriginalXiFiniteAverage432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851 MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}[MeasurableSpace Z]
variable [LinearOrder (SignedSlot (Slot m))]
theorem actualOldNativeXiSameDrawLiteralW1Borel432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    [MeasurableSpace (ActualXiPositivePairDraw432 n m H)]
    [MeasurableSingletonClass (ActualXiPositivePairDraw432 n m H)]
    (R:ℕ→ℝ)(s:Finset SU2)(V:Z→Config m)(U:Z→Config n)
    (gf:Z→Site n→SU2)(gc:Z→Site m→SU2)
    (hV:Measurable V)(hU:Measurable U)(hgf:Measurable gf)(hgc:Measurable gc)
    (tag:Site m→HardTwo.FrameOrder)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)
    (z0:ActualXiPositivePairDraw432 n m H×Z)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (rare:ActualXiPositivePairDraw432 n m H×Z→Prop)
    (hRare:MeasurableSet {z|rare z}):
    let p:=actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ
    Measurable (actualOldNativeXiLiteralW1Observer432 L hL hNM (p z0) p cutF cutC η K a wave keep key out h rare):=by
  intro p
  have hh:=actualOldNativeXiPairMapRoles432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
    R s V U gf gc hV hU hgf hgc tag d0 χ hχ
  exact actualOldNativeXiLiteralW1ObserverBorel432 L hL hNM (p z0) p hh.2.2.2 hh.2.2.1 hh.1 hh.2.1
    cutF cutC η K a wave keep key out h rare hRare

#print axioms actualOldNativeXiSameDrawLiteralW1Borel432
theorem actualOldNativeXiSameDrawLiteralW1AverageBorel432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    [MeasurableSpace (ActualXiPositivePairDraw432 n m H)]
    [MeasurableSingletonClass (ActualXiPositivePairDraw432 n m H)]
    (R:ℕ→ℝ)(s:Finset SU2)(V:Z→Config m)(U:Z→Config n)
    (gf:Z→Site n→SU2)(gc:Z→Site m→SU2)
    (hV:Measurable V)(hU:Measurable U)(hgf:Measurable gf)(hgc:Measurable gc)
    (tag:Site m→HardTwo.FrameOrder)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)
    (z0:ActualXiPositivePairDraw432 n m H×Z)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (rare:ActualXiPositivePairDraw432 n m H×Z→Prop)
    (hRare:MeasurableSet {z|rare z}):
    let p:=actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ
    let O:=actualOldNativeXiLiteralW1Observer432 L hL hNM (p z0) p cutF cutC η K a wave keep key out h rare
    Measurable (actualOldNativeXiFiniteAverage432 H (fun b z=>O (b,z))):=by
  intro p O
  have hO:Measurable O:=
    actualOldNativeXiSameDrawLiteralW1Borel432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
      R s V U gf gc hV hU hgf hgc tag d0 χ hχ z0 cutF cutC η K a wave keep key out h rare hRare
  exact actualOldNativeXiFiniteAverageBorel432 H _ (fun b=>hO.comp (measurable_const.prodMk measurable_id))

#print axioms actualOldNativeXiSameDrawLiteralW1AverageBorel432

end
end Step17Source.Occupied.Marked
