import ActualOldNativeXiFixedDrawHeldW1Values432
import ActualOldNativeHeldRawFieldBorel432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851 MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option quotPrecheck false
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (q:ℕ)[NeZero q]:NeZero (384*q):=⟨by have hq:=NeZero.ne q;omega⟩
variable {n m:ℕ}[NeZero n][NeZero m]


variable {I Rrow:Type}[Fintype I][DecidableEq I][Fintype Rrow]
variable [LinearOrder (SignedSlot (Slot m))]



open XuGap.Sprint19 Step17Source.Occupied.HardTwo
variable (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) Rrow)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)

/-- Exact held physical W1 values on the original same Gaussian active
chart and same fixed positive ξ draw. U is not independently supplied. -/
abbrev actualOldNativeXiLiteralGaussianHeldW1Values432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (b:ActualXiPositivePairDraw432 n m H)
    (z0:I→ℝ)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V (actualHeldNativeField w A g Ubar UF frozen) gf gc tag d0 χ b z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ):=
  actualOldNativeXiFixedDrawHeldW1Values432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V (actualHeldNativeField w A g Ubar UF frozen) gf gc tag d0 χ b z0 cutF cutC η K a wave keep key out h

theorem actualOldNativeXiLiteralGaussianHeldW1CoeffBorel432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (b:ActualXiPositivePairDraw432 n m H)
    (z0:I→ℝ)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V (actualHeldNativeField w A g Ubar UF frozen) gf gc tag d0 χ b z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (hχ:Measurable χ):
    let W1:=actualOldNativeXiLiteralGaussianHeldW1Values432 w A g Ubar UF frozen
      L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V gf gc tag d0 χ b z0 cutF cutC η K a wave keep key out h
    (∀i q,Measurable (fun z=>W1.openCoeff z i q))∧
    (∀i j q,Measurable (fun z=>W1.pairCoeff z i j q))∧Measurable W1.scalar:=
  actualOldNativeXiFixedDrawHeldW1CoeffBorel432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V (actualHeldNativeField w A g Ubar UF frozen) gf gc tag d0 χ b z0 cutF cutC η K a wave keep key out h
    (actualOldNativeHeldRawFieldBorel432 w A g Ubar UF frozen) hχ

#print axioms actualOldNativeXiLiteralGaussianHeldW1Values432
#print axioms actualOldNativeXiLiteralGaussianHeldW1CoeffBorel432
end
end Step17Source.Occupied.Marked
