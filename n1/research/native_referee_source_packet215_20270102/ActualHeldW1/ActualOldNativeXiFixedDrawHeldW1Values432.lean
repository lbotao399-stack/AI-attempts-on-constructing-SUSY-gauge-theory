import ActualOldNativeXiLiteralW1ValuesCoeffBorel432
import ActualOldNativeXiPairMap432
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


variable {Z:Type}[MeasurableSpace Z]
variable [LinearOrder (SignedSlot (Slot m))]


/-- Same literal original fine/coarse repair ξ draw, fixed two Haar
frames and stage tag, evaluated on the same held raw field U(z).
No independently supplied primitive W bank. -/
abbrev actualOldNativeXiFixedDrawHeldPair432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)(U:Z→Config n)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (b:ActualXiPositivePairDraw432 n m H)(z:Z):ActualOldNativeHeldPair432 n m:=
  actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s (fun _=>V)
    U (fun _=>gf) (fun _=>gc) tag d0 χ (b,z)

abbrev actualOldNativeXiFixedDrawHeldW1Values432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)(U:Z→Config n)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (b:ActualXiPositivePairDraw432 n m H)
    (z0:Z)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ):=
  let p:=actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b
  actualOldNativeXiLiteralW1Values432 L hL hNM (p z0) p cutF cutC η K a wave keep key out h

theorem actualOldNativeXiFixedDrawHeldW1CoeffBorel432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Config m)(U:Z→Config n)
    (gf:Site n→SU2)(gc:Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (b:ActualXiPositivePairDraw432 n m H)
    (z0:Z)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)
    (keep:ActualOldNativePrimitiveKeep432 (actualOldNativeXiLiteralW1Bank432 L hL hNM
      (actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b z0) cutF cutC η K a wave))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))(h:ℝ)
    (hU:Measurable U)(hχ:Measurable χ):
    let W1:=actualOldNativeXiFixedDrawHeldW1Values432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b z0 cutF cutC η K a wave keep key out h
    (∀i q,Measurable (fun z=>W1.openCoeff z i q))∧
    (∀i j q,Measurable (fun z=>W1.pairCoeff z i j q))∧Measurable W1.scalar:=by
  let p:=actualOldNativeXiFixedDrawHeldPair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ b
  have hh:=actualOldNativeOriginalXiPairJointRoles432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
    b.1.val b.2.val b.1.property b.2.property R s (fun _=>V) U
    (fun _=>gf) (fun _=>gc) measurable_const hU measurable_const measurable_const tag d0 χ hχ
  exact actualOldNativeXiLiteralW1ValuesCoeffBorel432 L hL hNM (p z0) p hh.2.2.2 hh.2.2.1 hh.1 hh.2.1
    cutF cutC η K a wave keep key out h
#print axioms actualOldNativeXiFixedDrawHeldW1Values432
#print axioms actualOldNativeXiFixedDrawHeldW1CoeffBorel432
end
end Step17Source.Occupied.Marked
