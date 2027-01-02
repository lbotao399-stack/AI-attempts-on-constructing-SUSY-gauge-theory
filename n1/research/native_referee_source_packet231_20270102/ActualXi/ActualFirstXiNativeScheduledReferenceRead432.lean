import ActualFirstXiNativeScheduledReference432
/-! Exact original Xi physical geometry exposed to the selected raw
read packet. The cell/closure is the same literal periodic cell used
by actualFirstXiNativeScheduledReference432, not a free read record. -/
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
local notation "Cubes"   =>   actualOriginalCubes432 H C0 hH h0 hRoom ξ hξ
private theorem actualFirstXiPeriodLarge432 (h:2000*H<n):44*H<n:=by omega
local notation "Strat"   =>   actualOriginalPeriodicStratification432 H C0 hH h0 (actualFirstXiPeriodLarge432 H hPeriod) hRoom ξ hξ

abbrev ActualFirstXiNativeCell432:=ActualPeriodicCell432 (1000*H) ξ Cubes

def actualFirstXiNativeCellComplex432:
    CellComplex (n:=n) (Cell:=ActualFirstXiNativeCell432 C0 H h0 hH hRoom ξ hξ):=
  actualPeriodicCellComplex432 (1000*H) ξ Cubes Strat

theorem actualFirstXiNativeScheduledReferenceReadEq432 (U V:Config n)
    (g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)(e:Link n)
    (h:∀q∈(actualFirstXiNativeCellComplex432 C0 H h0 hH hRoom hPeriod ξ hξ).closure
      ((actualFirstXiNativeCellComplex432 C0 H h0 hH hRoom hPeriod ξ hξ).owns e),U q=V q):
    actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hPeriod ξ hξ R s U g e=
      actualFirstXiNativeScheduledReference432 C0 H h0 hH hRoom hPeriod ξ hξ R s V g e:=by
  exact actualOldNativeGraphScheduledReferenceReadEq432 U V (fun x => (g x)⁻¹)
    (actualFirstXiNativeCellComplex432 C0 H h0 hH hRoom hPeriod ξ hξ)
    (1/(C0:ℝ)) (fun k => R k/C0)
    (actualPeriodicDimensionRank432 (1000*H) ξ Cubes)
    (actualOriginalPhysicalOrderedCellNet432 (1000*H) ξ Cubes s) 5 e h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstXiNativeCellComplex432
#print axioms Step17Source.Occupied.Marked.actualFirstXiNativeScheduledReferenceReadEq432
