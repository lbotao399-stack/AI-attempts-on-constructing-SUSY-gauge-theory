import ActualOldNativeOriginalXiAllFourCaps432
import ActualOldNativeOriginalPositiveXiLaw432
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
 XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

/-- Fixed actual original repair law and all four physical weak
references. Fine/coarse ξ draw uses the literal product of original
instructionLaw weights with its exact mass one. The geometric cap
holds for EVERY positive original draw and arbitrary original raw
fields/gf/gc, not a conditioned fitted law. No Haar or physical
interacting normalization is claimed by this ξ-only mass theorem. -/
theorem actualOriginalXiAllFourCapsMass432(η:ℝ)(hη:0<η):
    ∃(C0 H:ℕ)(R:ℕ→ℝ)(s:Finset SU2)(d0:ℝ),
    0<d0∧d0<1∧
    ∃h0:0<C0,∃hH:0<H,∃hRoom:2*C0*(16*4001^4+1)≤H,
    ∀(n m:ℕ)[NeZero n][NeZero m](L:ℕ)(hL:0<L)(hNM:n=L*m)
      (hFine:768000*H<n)(hCoarse:768000*H<m)
      (V:Config m)(gf:Site n→SU2)(gc:Site m→SU2)(tag:Site m→HardTwo.FrameOrder)(χ:ℝ→ℝ)
      (hχ:∀u,0≤χ u∧χ u≤1)(U:Config n),
    (∑a:ActualOriginalPositiveXi432 (n:=n) H×ActualOriginalPositiveXi432 (n:=m) H,
      instructionLaw (384*(1000*H)) a.1.val * instructionLaw (384*(1000*H)) a.2.val=1) ∧
    ∀a:ActualOriginalPositiveXi432 (n:=n) H×ActualOriginalPositiveXi432 (n:=m) H,
      let P:=actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom
        (by omega) (by omega) a.1.val a.2.val a.1.property a.2.property R s V gf gc tag d0 χ
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (P.pair U).Vstar x j i)≤η)∧
      (∀ x:Site m,∀ j i:Fin 4,chord (plaquetteGroup (P.pair U).Ustar x j i)≤η)∧
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (P.pair U).Vf x j i)≤η)∧
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (P.pair U).Vcolumn x j i)≤η):=by
  obtain ⟨C0,H,R,s,d0,hd0,hd1,h0,hH,hRoom,hcap⟩:=actualOldNativeOriginalXiAlignedAllFourCaps432 η hη
  refine ⟨C0,H,R,s,d0,hd0,hd1,h0,hH,hRoom,?_⟩
  intro n m instn instm L hL hNM hFine hCoarse V gf gc tag χ hχ U
  refine ⟨actualOriginalPositiveXiPairMass432 H hFine hCoarse,?_⟩
  intro a
  exact hcap n m L hL hNM (by omega) (by omega) a.1.val a.2.val a.1.property a.2.property V gf gc tag χ hχ U

#print axioms actualOriginalXiAllFourCapsMass432
end
end Step17Source.Occupied.Marked
