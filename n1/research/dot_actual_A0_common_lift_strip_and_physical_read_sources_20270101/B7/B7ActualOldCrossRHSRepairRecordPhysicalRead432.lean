import B7ActualOldCrossRHSRepairScheduleRead432

/-! Literal direct RHS repaired field cross-completion reentry.
The actual decoded ξ local cell geometry relation is on the
native extended original complex; virtual nonphysical rank5
cells never occur among physical requested owners. Raw field
and site Haar frame agree exactly on complete physical closure.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
noncomputable section
variable {n:ℕ}[NeZero n]
variable (RF RF':ActualOldRHSRepairInstruction432 (n:=n))
variable (U V:Config n)(gf gf':Site n→SU2)(a:ℝ)(R:ℕ→ℝ)
local notation "CC"=>actualExtendedRepairCellComplex432 RF.cells
local notation "DD"=>actualExtendedRepairCellComplex432 RF'.cells
local notation "Rank1"=>actualExtendedRepairRank432 RF.rank
local notation "Rank2"=>actualExtendedRepairRank432 RF'.rank
local notation "Net1"=>actualExtendedRepairNet432 RF.net
local notation "Net2"=>actualExtendedRepairNet432 RF'.net
local notation "U1"=>gaugeFrame gf U
local notation "U2"=>gaugeFrame gf' V

/-- Geometry-only relation on actual decoded physical owner
cells; original full local record equality (same rank/net and
owner closures) comes from actual ξ reads. The frame input
difference is handled at the genuine queried raw links, not a
new frame or region-dependent sample. -/
variable {rel:∀c:Sum RF.Cell (Site n×Fin 4),
  Sum RF'.Cell (Site n×Fin 4)→Prop}
variable (G:ActualOldCrossRepairGeometry432 CC DD U1 U2 Rank1 Rank2 Net1 Net2 rel)

theorem actualOldCrossRHSRepairRecordReadEq432(e:Link n)
    (h:rel (CC.owns e) (DD.owns e))
    (h1:gf e.1=gf' e.1)(h2:gf (advance e.1 e.2)=gf' (advance e.1 e.2)):
    actualOldRHSRepairRecordValue432 U gf a R RF e=
      actualOldRHSRepairRecordValue432 V gf' a R RF' e:=by
  have hv:=actualOldCrossGeneratedReferenceEq432 CC DD U1 U2 a
    (actualExtendedRepairTolerance432 R) Rank1 Rank2 Net1 Net2 G 5 e h
  unfold actualOldRHSRepairRecordValue432 actualPhysicalRepairGeneratedReference432 gaugeFrame
  rw [h1,h2,hv]

end
end Step17Source.Occupied.Marked
