import ActualOldNativeOriginalXiPairJointRoles432
import ActualOldNativeOriginalPositiveXiLaw432
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

abbrev ActualXiPositivePairDraw432 (n m H:ℕ)[NeZero n][NeZero m]:Type:=
  ActualOriginalPositiveXi432 (n:=n) H×ActualOriginalPositiveXi432 (n:=m) H

variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}[MeasurableSpace Z]

/-- Joint Borel of all actual physical aligned pair roles with the
literal positive original ξ pair draw as a finite discrete argument.
The group variables and both Haar frames may vary together. This
is the same actual Rpair and no fresh measurable completion. -/
theorem actualOldNativeOriginalXiPositivePairJointRoles432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    [MeasurableSpace (ActualXiPositivePairDraw432 n m H)]
    [MeasurableSingletonClass (ActualXiPositivePairDraw432 n m H)]
    (R:ℕ→ℝ)(s:Finset SU2)(V:Z→Config m)(U:Z→Config n)
    (gf:Z→Site n→SU2)(gc:Z→Site m→SU2)
    (hV:Measurable V)(hU:Measurable U)(hgf:Measurable gf)(hgc:Measurable gc)
    (tag:ActualXiPositivePairDraw432 n m H→Site m→HardTwo.FrameOrder)
    (d0:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ):
    let p:=fun z:ActualXiPositivePairDraw432 n m H×Z=>
      (actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
        z.1.1.val z.1.2.val z.1.1.property z.1.2.property R s
        (V z.2) (gf z.2) (gc z.2) (tag z.1) d0 χ).pair (U z.2)
    Measurable (fun z=>(p z).Vstar)∧Measurable (fun z=>(p z).Ustar)∧
      Measurable (fun z=>(p z).Vf)∧Measurable (fun z=>(p z).Vcolumn):=by
  intro p
  let f:=fun a:ActualXiPositivePairDraw432 n m H=>fun z:Z=>
    (actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
      a.1.val a.2.val a.1.property a.2.property R s (V z) (gf z) (gc z) (tag a) d0 χ).pair (U z)
  have h:∀a:ActualXiPositivePairDraw432 n m H,
      Measurable (fun z=>(f a z).Vstar)∧Measurable (fun z=>(f a z).Ustar)∧
      Measurable (fun z=>(f a z).Vf)∧Measurable (fun z=>(f a z).Vcolumn):=fun a=>
    actualOldNativeOriginalXiPairJointRoles432 L hL hNM C0 H h0 hH hRoom hFine hCoarse
      a.1.val a.2.val a.1.property a.2.property R s V U gf gc hV hU hgf hgc (tag a) d0 χ hχ
  exact ⟨actualOldNativeFiniteInstructionJointMeasurable432 (fun a z=>(f a z).Vstar) (fun a=>(h a).1),
    actualOldNativeFiniteInstructionJointMeasurable432 (fun a z=>(f a z).Ustar) (fun a=>(h a).2.1),
    actualOldNativeFiniteInstructionJointMeasurable432 (fun a z=>(f a z).Vf) (fun a=>(h a).2.2.1),
    actualOldNativeFiniteInstructionJointMeasurable432 (fun a z=>(f a z).Vcolumn) (fun a=>(h a).2.2.2)⟩

#print axioms actualOldNativeOriginalXiPositivePairJointRoles432
end
end Step17Source.Occupied.Marked
