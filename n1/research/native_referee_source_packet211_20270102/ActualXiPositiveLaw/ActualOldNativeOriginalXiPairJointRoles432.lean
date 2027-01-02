
import ActualOldNativeOriginalXiAlignedRepair432
import ActualOldNativeJointScheduledPairBorel432
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable {n m:ℕ}[NeZero n][NeZero m]{Z:Type}[MeasurableSpace Z]

/-- Same actual ξ-instantiated physical pair, with both original Haar
site frames and both physical group inputs allowed to vary. Fixed
ξ and tag are the actual discrete instruction draw, not a chosen
reference field. -/
theorem actualOldNativeOriginalXiPairJointRoles432
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (ξf:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ξc:DisplacementFields (n:=m) (384*(1000*H))×ScaledMarks m PhysicalSignedTagGroup)
    (hf:0 < instructionLaw (384*(1000*H)) ξf)(hc:0 < instructionLaw (384*(1000*H)) ξc)
    (R:ℕ → ℝ)(s:Finset SU2)(V:Z → Config m)(U:Z → Config n)
    (gf:Z → Site n → SU2)(gc:Z → Site m → SU2)
    (hV:Measurable V)(hU:Measurable U)(hgf:Measurable gf)(hgc:Measurable gc)
    (tag:Site m → HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ → ℝ)(hχ:Measurable χ):
    let p:=fun z=>(actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom
      hFine hCoarse ξf ξc hf hc R s (V z) (gf z) (gc z) tag d0 χ).pair (U z)
    Measurable (fun z=>(p z).Vstar)∧Measurable (fun z=>(p z).Ustar)∧
      Measurable (fun z=>(p z).Vf)∧Measurable (fun z=>(p z).Vcolumn):=by
  intro p
  let C:=actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom
    hFine hCoarse ξf ξc hf hc R s (fun _=>1) (fun _=>1) (fun _=>1) tag d0 χ
  let F:=actualOldNativeHeldAuxForest432 L hL hNM tag
  exact actualOldNativeHeldAlignedScheduledJointBorel432 L U V gf gc hU hV hgf hgc
    C.CF C.CC C.aF C.aC C.RF C.RC C.rankF C.rankC C.netF C.netC C.KF C.KC
    d0 χ hχ F

#print axioms actualOldNativeOriginalXiPairJointRoles432
end
end Step17Source.Occupied.Marked
