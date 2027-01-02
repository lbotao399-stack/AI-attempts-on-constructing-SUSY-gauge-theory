
import ActualOldNativeOriginalXiFixedReferenceCap432
import ActualOldNativeScheduledPairBorel432
import ActualOldNativeOriginalGeneratedReferenceCap432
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

/-- Construct the exact first aligned pair instruction from two original
independent ξ rosters and the original fixed site frames. The raw free
column and aligned compatible fine reference are still those of the
strict ScheduledPairBorel module. No independent reference field. -/
def actualOldNativeOriginalXiAlignedRepair432
    {n m:ℕ}[NeZero n][NeZero m]
    (L:ℕ)(hL:0<L)(hNM:n=L*m)(C0 H:ℕ)(h0:0<C0)(hH:0<H)
    (hRoom:2*C0*(16*4001^4+1)≤H)(hFine:2000*H<n)(hCoarse:2000*H<m)
    (ξf:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
    (ξc:DisplacementFields (n:=m) (384*(1000*H))×ScaledMarks m PhysicalSignedTagGroup)
    (hf:0 < instructionLaw (384*(1000*H)) ξf)(hc:0 < instructionLaw (384*(1000*H)) ξc)
    (R:ℕ  →  ℝ)(s:Finset SU2)(V:Config m)
    (gf:Site n  →  SU2)(gc:Site m  →  SU2)(tag:Site m  →  HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ  →  ℝ):
    ActualOldNativeAlignedScheduledRepair432 n m
      (ActualPeriodicCell432 (1000*H) ξf (actualOriginalCubes432 H C0 hH h0 hRoom ξf hf))
      (ActualPeriodicCell432 (1000*H) ξc (actualOriginalCubes432 H C0 hH h0 hRoom ξc hc)):=by
  let of:=actualOriginalCubes432 H C0 hH h0 hRoom ξf hf
  let oc:=actualOriginalCubes432 H C0 hH h0 hRoom ξc hc
  let Gf:=actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξf hf
  let Gc:=actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξc hc
  exact {
    L:=L
    hL:=hL
    hNM:=hNM
    V:=V
    gf:=gf
    gc:=gc
    CF:=actualPeriodicCellComplex432 (1000*H) ξf of Gf
    CC:=actualPeriodicCellComplex432 (1000*H) ξc oc Gc
    aF:=1/(C0:ℝ)
    aC:=1/(C0:ℝ)
    RF:=fun k=>R k/C0
    RC:=fun k=>R k/C0
    rankF:=actualPeriodicDimensionRank432 (1000*H) ξf of
    rankC:=actualPeriodicDimensionRank432 (1000*H) ξc oc
    netF:=actualOriginalPhysicalOrderedCellNet432 (1000*H) ξf of s
    netC:=actualOriginalPhysicalOrderedCellNet432 (1000*H) ξc oc s
    KF:=5
    KC:=5
    tag:=tag
    d0:=d0
    χ:=χ }

/-- Same actual W1 pair, now with literal fixed before-period original
repair instructions, both fine and coarse reference caps. The coarse
raw V stays external and unchanged, and the actual raw U is still
the argument to the original aligned pair. -/
theorem actualOldNativeOriginalXiAlignedPairFixedCaps432 (η:ℝ)(hη:0<η):
    ∃(C0 H:ℕ)(R:ℕ  →  ℝ)(s:Finset SU2),
    ∃h0:0<C0,∃hH:0<H,∃hRoom:2*C0*(16*4001^4+1)≤H,
      ∀ (n m:ℕ)[NeZero n][NeZero m]
      (L:ℕ)(hL:0<L)(hNM:n=L*m)(hFine:2000*H<n)(hCoarse:2000*H<m)
      (ξf:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
      (ξc:DisplacementFields (n:=m) (384*(1000*H))×ScaledMarks m PhysicalSignedTagGroup)
      (hf:0 < instructionLaw (384*(1000*H)) ξf)(hc:0 < instructionLaw (384*(1000*H)) ξc)
      (V:Config m)(gf:Site n  →  SU2)(gc:Site m  →  SU2)(tag:Site m  →  HardTwo.FrameOrder)(d0:ℝ)(χ:ℝ  →  ℝ)
      (U:Config n),
      let Rpair:=actualOldNativeOriginalXiAlignedRepair432 L hL hNM C0 H h0 hH hRoom hFine hCoarse ξf ξc hf hc R s V gf gc tag d0 χ
      (∀ x:Site n,∀ j i:Fin 4,chord (plaquetteGroup (Rpair.pair U).Vstar x j i)≤η)∧
      (∀ x:Site m,∀ j i:Fin 4,chord (plaquetteGroup (Rpair.pair U).Ustar x j i)≤η):=by
  obtain ⟨C0,H,R,s,h0,hH,hRoom,hcap⟩:=actualOriginalXiFixedReferenceCap432 η hη
  refine ⟨C0,H,R,s,h0,hH,hRoom,?_⟩
  intro n m instn instm L hL hNM hFine hCoarse ξf ξc hf hc V gf gc tag d0 χ U
  dsimp only
  constructor
  · intro x j i
    change chord (plaquetteGroup (gaugeFrame gf
      (generatedReference (actualPeriodicCellComplex432 (1000*H) ξf _
        (actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξf hf))
        (gaugeFrame (fun y=>(gf y)⁻¹) U) (1/(C0:ℝ)) (fun k=>R k/C0)
        (actualPeriodicDimensionRank432 (1000*H) ξf _)
        (actualOriginalPhysicalOrderedCellNet432 (1000*H) ξf _ s) 5)) x j i)≤η
    rw [gaugeFramePlaquetteChord]
    exact hcap n hFine ξf hf (gaugeFrame (fun y=>(gf y)⁻¹) U) x j i
  · intro x j i
    change chord (plaquetteGroup (gaugeFrame gc
      (generatedReference (actualPeriodicCellComplex432 (1000*H) ξc _
        (actualOriginalPeriodicStratification432 H C0 hH h0 (by omega) hRoom ξc hc))
        (gaugeFrame (fun y=>(gc y)⁻¹) V) (1/(C0:ℝ)) (fun k=>R k/C0)
        (actualPeriodicDimensionRank432 (1000*H) ξc _)
        (actualOriginalPhysicalOrderedCellNet432 (1000*H) ξc _ s) 5)) x j i)≤η
    rw [gaugeFramePlaquetteChord]
    exact hcap m hCoarse ξc hc (gaugeFrame (fun y=>(gc y)⁻¹) V) x j i
#print axioms actualOldNativeOriginalXiAlignedPairFixedCaps432
end
end Step17Source.Occupied.Marked
