import ActualOldNativeOriginalXiFixedReferenceCap432
/-! Exact literal original Xi on one physical grid, same periodic
cell/rank/net and finite selected generated reference in a supplied
Haar frame. This is the actual single-grid reference used separately
on raw2N and coarse M before the literal hard MID product. No fitted
geometry or independently selected weak field. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualFiniteSU2OverlapU01
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualRepairReferenceGenerated851
 XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance (n:ℕ)[NeZero n]:NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable {n:ℕ}[NeZero n]
variable (C0 H:ℕ)(h0:0 < C0)(hH:0 < H)(hRoom:2*C0*(16*4001^4+1)≤H)
variable (hPeriod:2000*H<n)
variable (ξ:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
variable (hξ:0 < instructionLaw (384*(1000*H)) ξ)
variable (R:ℕ→ℝ)(s:Finset SU2)
local notation "Cubes"  =>  actualOriginalCubes432 H C0 hH h0 hRoom ξ hξ
private theorem actualFirstXiPeriodLarge432 (h:2000*H<n):44*H<n:=by omega
local notation "Strat"  =>  actualOriginalPeriodicStratification432 H C0 hH h0 (actualFirstXiPeriodLarge432 H hPeriod) hRoom ξ hξ
def actualFirstXiNativeScheduledReference432 (U:Config n)(g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2):Config n:=
  actualOldNativeGraphScheduledReference432 U (fun x => (g x)⁻¹)
    (actualPeriodicCellComplex432 (1000*H) ξ Cubes Strat)
    (1/(C0:ℝ)) (fun k => R k/C0)
    (actualPeriodicDimensionRank432 (1000*H) ξ Cubes)
    (actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ Cubes s) 5

theorem actualFirstXiNativeScheduledReferenceReentry432 (U:Config n)(g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2):
    actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hPeriod ξ hξ R s U g=
      gaugeFrame (fun x => (g x)⁻¹)
        (generatedReference (actualPeriodicCellComplex432 (1000*H) ξ Cubes Strat)
          (gaugeFrame g U) (1/(C0:ℝ)) (fun k => R k/C0)
          (actualPeriodicDimensionRank432 (1000*H) ξ Cubes)
          (actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ Cubes s) 5):=by
  unfold actualFirstXiNativeScheduledReference432 actualOldNativeGraphScheduledReference432
  simp only [inv_inv]

theorem actualFirstXiNativeScheduledReferenceUniformCap432 (η:ℝ)(hη:0 < η):
    ∃(C0 H:ℕ)(R:ℕ→ℝ)(s:Finset SU2),
    ∃h0:0 < C0,∃hH:0 < H,∃hRoom:2*C0*(16*4001^4+1)≤H,
      ∀ (n:ℕ) [NeZero n] (hPeriod:2000*H<n)
      (ξ:DisplacementFields (n:=n) (384*(1000*H))×ScaledMarks n PhysicalSignedTagGroup)
      (hξ:0 < instructionLaw (384*(1000*H)) ξ)
      (U:Config n)(g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(j i:Fin 4),
      chord (plaquetteGroup (actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom
        hPeriod ξ hξ R s U g) x j i)≤η:=by
  obtain ⟨C0,H,R,s,h0,hH,hRoom,hcap⟩:=actualOriginalXiFixedReferenceCap432 η hη
  refine ⟨C0,H,R,s,h0,hH,hRoom,?_⟩
  intro n _ hPeriod ξ hξ U g x j i
  rw [actualFirstXiNativeScheduledReferenceReentry432, gaugeFramePlaquetteChord]
  exact hcap n hPeriod ξ hξ (gaugeFrame g U) x j i

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstXiNativeScheduledReference432
#print axioms Step17Source.Occupied.Marked.actualFirstXiNativeScheduledReferenceReentry432
#print axioms Step17Source.Occupied.Marked.actualFirstXiNativeScheduledReferenceUniformCap432
