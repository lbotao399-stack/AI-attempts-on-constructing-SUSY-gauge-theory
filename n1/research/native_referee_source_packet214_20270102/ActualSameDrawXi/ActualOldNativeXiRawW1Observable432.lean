import ActualOldNativeXiSameDrawW1Average432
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

/-- Literal raw Config observable for the original active-Haar owner
integral. Coarse V, the two Haar frames and the original stage tag are
fixed during the raw U integration. The ξ draw is the original positive
pair roster; p0 is the same instruction at the fixed raw/draw z0. -/
abbrev actualOldNativeXiRawW1Observable432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (z0:ActualXiPositivePairDraw432 n m H×Config n)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s
        (fun _=>V) id (fun _=>gf) (fun _=>gc) tag d0 χ z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (rare:Config n→Prop):Config n→ℂ:=
  let p:=actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s
    (fun _=>V) id (fun _=>gf) (fun _=>gc) tag d0 χ
  let O:=actualOldNativeXiLiteralW1Observer432 L hL hNM (p z0) p cutF cutC η K a wave keep key out h (fun z=>rare z.2)
  actualOldNativeXiFiniteAverage432 H (fun b U=>O (b,U))

theorem actualOldNativeXiRawW1ObservableBorel432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    [MeasurableSpace (ActualXiPositivePairDraw432 n m H)]
    [MeasurableSingletonClass (ActualXiPositivePairDraw432 n m H)]
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)
    (z0:ActualXiPositivePairDraw432 n m H×Config n)
    (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s
        (fun _=>V) id (fun _=>gf) (fun _=>gc) tag d0 χ z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (rare:Config n→Prop)(hRare:MeasurableSet {U:Config n|rare U}):
    Measurable (actualOldNativeXiRawW1Observable432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V gf gc tag d0 χ
      z0 cutF cutC η K a wave keep key out h rare):=by
  exact actualOldNativeXiSameDrawLiteralW1AverageBorel432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
    R s (fun _=>V) id (fun _=>gf) (fun _=>gc) measurable_const measurable_id measurable_const measurable_const
    tag d0 χ hχ z0 cutF cutC η K a wave keep key out h
    (fun z=>rare z.2) (measurable_snd hRare)

#print axioms actualOldNativeXiRawW1Observable432
#print axioms actualOldNativeXiRawW1ObservableBorel432
end
end Step17Source.Occupied.Marked
