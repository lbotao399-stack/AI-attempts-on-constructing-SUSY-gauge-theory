import ActualOldNativeOriginalXiPositivePairJointRoles432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}[MeasurableSpace Z]

open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
open scoped BigOperators
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩


/-- Same original stage physical pair at the actual positive ξ draw,
same fixed stage frame order, and same raw physical fields/frames. -/
def actualOldNativeXiPairMap432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (R:ℕ→ℝ)(s:Finset SU2)(V:Z→Config m)(U:Z→Config n)
    (gf:Z→Site n→SU2)(gc:Z→Site m→SU2)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)
    (z:ActualXiPositivePairDraw432 n m H×Z):ActualOldNativeHeldPair432 n m:=
  (actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
    z.1.1.val z.1.2.val z.1.1.property z.1.2.property R s (V z.2) (gf z.2) (gc z.2) tag d0 χ).pair (U z.2)

theorem actualOldNativeXiPairMapRoles432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    [MeasurableSpace (ActualXiPositivePairDraw432 n m H)]
    [MeasurableSingletonClass (ActualXiPositivePairDraw432 n m H)]
    (R:ℕ→ℝ)(s:Finset SU2)(V:Z→Config m)(U:Z→Config n)
    (gf:Z→Site n→SU2)(gc:Z→Site m→SU2)
    (hV:Measurable V)(hU:Measurable U)(hgf:Measurable gf)(hgc:Measurable gc)
    (tag:Site m→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    let p:=actualOldNativeXiPairMap432 L hL hNM C0 H h0 hH hRoom hFine hCoarse R s V U gf gc tag d0 χ
    Measurable (fun z=>(p z).Vstar)∧Measurable (fun z=>(p z).Ustar)∧
      Measurable (fun z=>(p z).Vf)∧Measurable (fun z=>(p z).Vcolumn):=
  actualOldNativeOriginalXiPositivePairJointRoles432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
    R s V U gf gc hV hU hgf hgc (fun _=>tag) d0 χ hχ
#print axioms actualOldNativeXiPairMap432
#print axioms actualOldNativeXiPairMapRoles432
end
end Step17Source.Occupied.Marked
