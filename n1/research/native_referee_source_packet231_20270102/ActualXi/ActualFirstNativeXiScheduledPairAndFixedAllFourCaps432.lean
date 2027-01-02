import ActualFirstXiNativeScheduledReference432
import ActualFirstNativeMIDCore432
import ActualFirstNativeMIDForestCoherent432
import ActualFirstRawMIDNativeFourTileBound432
import ActualFirstNativeAlignedPairCommonRawReferenceCap432



/-! Exact factored original FIRST positive Xi: same native raw2N and
coarse M literal periodic selected reference, then true hard MID product
only on raw2N, same original MID forest and same raw outer undo for both
aligned fields. No dependent repair geometry macro in Paper graph. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
 XuGap.ActualNativeSignedRootedPredictor851 MeasureTheory
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (L:ℕ)(hL:0 < L)(hNM:N.val=L*M.val)(C0 H:ℕ)(h0:0 < C0)(hH:0 < H)
variable (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<(N*2).val)(hCoarse:2000*H<M.val)
variable (ξf:DisplacementFields (n:=(N*2).val) (384*(1000*H))×ScaledMarks (N*2).val PhysicalSignedTagGroup)
variable (ξc:DisplacementFields (n:=M.val) (384*(1000*H))×ScaledMarks M.val PhysicalSignedTagGroup)
variable (hf:0 < instructionLaw (384*(1000*H)) ξf)(hc:0 < instructionLaw (384*(1000*H)) ξc)
variable (R:ℕ→ℝ)(s:Finset SU2)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)


def actualFirstNativeXiScheduledPair432
    (U:Config (N*2).val)(W:Config M.val)
    (gf:XuGap.ActualFiniteSU2OverlapU01.Site (N*2).val→SU2)
    (gc:XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2):ActualOldNativeHeldPair432 N.val M.val:=
  let VF:=actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hFine ξf hf R s U gf
  let Us:=actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hCoarse ξc hc R s W gc
  let Vs:=actualFirstNativeMID432 N cutF cutN VF
  let Vraw:=actualFirstNativeMID432 N cutF cutN U
  let forest:=actualOldNativeAuxiliaryForest432 L hL hNM tag
  ⟨Vs,Us,actualOldNativeGraphAlignedFine432 L Us Vraw Vs forest d0 χ,
    actualOldNativeGraphAlignedFine432 L Us Vraw Vraw forest d0 χ⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiScheduledPair432




/-! True before-period original repair scale selected once for raw2N
and coarse M. The actual first MID repair costs four raw plaquettes;
choose η/4 before both periods. No independent hGeom or repaired fields. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceGenerated851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
local instance (N:ℕ+):NeZero N.val:=⟨N.ne_zero⟩
theorem actualFirstNativeXiScheduledPairFixedAllFourCaps432(η:ℝ)(hη:0 < η):
    ∃(C0 H:ℕ)(R:ℕ→ℝ)(s:Finset SU2),
    ∃h0:0 < C0,∃hH:0 < H,∃hRoom:2*C0*(16*4001^4+1)≤H,
      ∀ (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
      (L:ℕ)(hL:0 < L)(hNM:N.val=L*M.val)
      (hFine:2000*H<(N*2).val)(hCoarse:2000*H<M.val)
      (ξf:DisplacementFields (n:=(N*2).val) (384*(1000*H))×ScaledMarks (N*2).val PhysicalSignedTagGroup)
      (ξc:DisplacementFields (n:=M.val) (384*(1000*H))×ScaledMarks M.val PhysicalSignedTagGroup)
      (hf:0 < instructionLaw (384*(1000*H)) ξf)(hc:0 < instructionLaw (384*(1000*H)) ξc)
      (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(d0:ℝ)(χ:ℝ→ℝ)(hd:0≤d0)(hχ:∀s,0≤χ s∧χ s≤1)
      (U:Config (N*2).val)(W:Config M.val)(gf:XuGap.ActualFiniteSU2OverlapU01.Site (N*2).val→SU2)(gc:XuGap.ActualFiniteSU2OverlapU01.Site M.val→SU2),
      let p:=actualFirstNativeXiScheduledPair432 N M cutF cutN L hL hNM C0 H h0 hH hRoom
        hFine hCoarse ξf ξc hf hc R s tag d0 χ U W gf gc
      (∀x i j,chord (plaquetteGroup p.Vstar x i j)≤η)∧
      (∀x i j,chord (plaquetteGroup p.Ustar x i j)≤η/4)∧
      (∀x i j,chord (plaquetteGroup p.Vf x i j)≤η/4+8*d0)∧
      (∀x i j,chord (plaquetteGroup p.Vcolumn x i j)≤η/4+8*d0):=by
  obtain ⟨C0,H,R,s,h0,hH,hRoom,hcap⟩:=actualFirstXiNativeScheduledReferenceUniformCap432 (η/4) (by positivity)
  refine ⟨C0,H,R,s,h0,hH,hRoom,?_⟩
  intro N M cutF cutN L hL hNM hFine hCoarse ξf ξc hf hc tag d0 χ hd hχ U W gf gc p
  let VF:=actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hFine ξf hf R s U gf
  let Us:=actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hCoarse ξc hc R s W gc
  have hraw:∀x i j,chord (plaquetteGroup VF x i j)≤η/4:=by
    intro x i j
    exact hcap (N*2).val hFine ξf hf U gf x i j
  have hVs:∀x i j,chord (plaquetteGroup p.Vstar x i j)≤η:=by
    intro x i j
    change chord (plaquetteGroup (actualFirstRawMIDConfig432 N cutN
      (actualFirstNativeFieldToPaper432 (N*2) cutF VF)) x i j)≤_
    rw [show η=4*(η/4) by ring]
    apply actualFirstRawMIDNativeUniformPlaquetteCap432 N cutF cutN
    intro q a b
    rw [actualFirstNativeFieldSourceInverse432]
    exact hraw q a b
  have hUs:∀x i j,chord (plaquetteGroup p.Ustar x i j)≤η/4:=by
    intro x i j
    exact hcap M.val hCoarse ξc hc W gc x i j
  exact ⟨hVs,hUs,actualFirstNativeAlignedPairCommonRawReferenceCap432 L hNM
    p.Ustar (actualFirstNativeMID432 N cutF cutN U) p.Vstar
    (actualOldNativeAuxiliaryForest432 L hL hNM tag) d0 (η/4) hd (by positivity) χ hχ hUs⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeXiScheduledPairFixedAllFourCaps432
