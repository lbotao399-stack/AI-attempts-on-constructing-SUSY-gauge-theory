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
theorem actualOldNativeXiSameDrawLiteralW1WeightedIntegral432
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
    (hRare:MeasurableSet {z|rare z})(μ:Measure Z)(D:ActualXiPositivePairDraw432 n m H×Z→ℂ)
    (hInt:∀b:ActualXiPositivePairDraw432 n m H,
      let p:=actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ
      let O:=actualOldNativeXiLiteralW1Observer432 L hL hNM (p z0) p cutF cutC η K a wave keep key out h rare
      Integrable (fun z=>D (b,z)*O (b,z)) μ):
    let p:=actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ
    let O:=actualOldNativeXiLiteralW1Observer432 L hL hNM (p z0) p cutF cutC η K a wave keep key out h rare
    (∫z, actualOldNativeXiFiniteAverage432 H (fun b z=>D (b,z)*O (b,z)) z ∂μ)=
      ∑b:ActualXiPositivePairDraw432 n m H,(actualOldNativeXiPairWeight432 H b:ℂ)*
        (∫z,D (b,z)*O (b,z)∂μ):=by
  intro p O
  exact actualOldNativeXiFiniteAverageIntegral432 H μ _ hInt

#print axioms actualOldNativeXiSameDrawLiteralW1WeightedIntegral432

end
end Step17Source.Occupied.Marked
