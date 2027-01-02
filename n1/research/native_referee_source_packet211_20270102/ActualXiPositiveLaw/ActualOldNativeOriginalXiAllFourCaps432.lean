import ActualOldNativeOriginalXiAlignedRepair432
import ActualOldNativeOriginalAlignedPlaquetteCap432
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
 XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
 XuGap.ActualNativeSignedRootedPredictor851 MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
/-- Same actual W1 pair, now with literal fixed before-period original
repair instructions, both fine and coarse reference caps. The coarse
raw V stays external and unchanged, and the actual raw U is still
the argument to the original aligned pair. -/
theorem actualOldNativeOriginalXiAlignedAllFourCaps432 (η:ℝ)(hη:0<η):
    ∃(C0 H:ℕ)(R:ℕ  →  ℝ)(s:Finset SU2)(d0:ℝ),
    0<d0∧d0<1∧
    ∃h0:0<C0,∃hH:0<H,∃hRoom:2*C0*(16*4001^4+1)≤H,
      ∀ (n m:ℕ)[NeZero n][NeZero m]
      (L:ℕ)(hL:0<L)(hNM:n=L*m)(hFine:2000*H<n)(hCoarse:2000*H<m)
      (ξf:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
      (ξc:DisplacementFields (n:=m) (384*(1000*H))×ScaledMarks m PhysicalSignedTagGroup)
      (hf:0 < instructionLaw (384*(1000*H)) ξf)(hc:0 < instructionLaw (384*(1000*H)) ξc)
      (V:Config m)(gf:Site n  →  SU2)(gc:Site m  →  SU2)(tag:Site m  →  HardTwo.FrameOrder)(χ:ℝ  →  ℝ)
      (hχ:∀s,0≤χ s∧χ s≤1)(U:Config n),
      let Rpair:=actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse ξf ξc hf hc R s V gf gc tag d0 χ
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (Rpair.pair U).Vstar x j i)≤η)∧
      (∀ x:Site m,∀ j i:Fin 4,chord (plaquetteGroup (Rpair.pair U).Ustar x j i)≤η) ∧
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (Rpair.pair U).Vf x j i)≤η) ∧
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (Rpair.pair U).Vcolumn x j i)≤η):=by
  have hη2:0<η/2:=by positivity
  obtain ⟨C0,H,R,s,h0,hH,hRoom,hcap⟩:=actualOldNativeOriginalXiAlignedPairFixedCaps432 (η/2) hη2
  let d0:=min (η/32) (1/2)
  have hd0:0<d0:=lt_min (by positivity) (by norm_num)
  have hd1:d0<1:=(min_le_right (η/32) (1/2)).trans_lt (by norm_num)
  have hReserve:η/2+8*d0≤η:=by
    have hh:d0≤η/32:=min_le_left _ _
    linarith
  refine ⟨C0,H,R,s,d0,hd0,hd1,h0,hH,hRoom,?_⟩
  intro n m instn instm L hL hNM hFine hCoarse ξf ξc hf hc V gf gc tag χ hχ U
  let P:=actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse ξf ξc hf hc R s V gf gc tag d0 χ
  have hp:=hcap n m L hL hNM hFine hCoarse ξf ξc hf hc V gf gc tag d0 χ U
  have hdf:0≤P.d0:=hd0.le
  have hChi:∀r,0≤P.χ r∧P.χ r≤1:=hχ
  have hTwo:=P.actualAlignedFineAndRawColumnPlaquetteCap432 U (η/2) hη2.le hdf hChi hp.2
  refine ⟨fun x j i=>(hp.1 x j i).trans (by linarith),fun x j i=>(hp.2 x j i).trans (by linarith),?_,?_⟩
  · intro x j i
    exact (hTwo.1 x j i).trans hReserve
  · intro x j i
    exact (hTwo.2 x j i).trans hReserve
#print axioms actualOldNativeOriginalXiAlignedAllFourCaps432
end
end Step17Source.Occupied.Marked
