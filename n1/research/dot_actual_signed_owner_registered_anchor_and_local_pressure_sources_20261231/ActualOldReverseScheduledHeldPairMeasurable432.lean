import ActualOldReverseSameXClipMeasurable432

/-! Actual same-X repaired pair joint Borel terminal. The
literal previous lower-ranked fitted reference is evaluated
on site-frame conjugated U, then undone. Both repaired fine
fields use their own actual tree; X is raw-column clip and
P1 the independently repaired Vstar. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap ActualFiniteSU2OverlapU01 ActualRepairReferenceCell851
  ActualRepairReferenceSchedule851 ActualRepairedGaugeFrame851
open MeasureTheory
noncomputable section
variable {Z JF JC FineCell CoarseCell:Type*}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(V:Z→Config n)(U:Z→Config m)
variable (gf:Z→Site n→SU2)(gc:Z→Site m→SU2)
variable (CF:CellComplex (n:=n)(Cell:=FineCell))
variable (CC:CellComplex (n:=m)(Cell:=CoarseCell))
variable (aF aC d0:ℝ)(RF RC:ℕ→ℝ)
variable (rankF:FineCell→ℕ)(rankC:CoarseCell→ℕ)
variable (keysF:FineCell→List JF)(keysC:CoarseCell→List JC)
variable (candF:Z→FineCell→JF→Site n→SU2)(candC:Z→CoarseCell→JC→Site m→SU2)
variable (kF kC:ℕ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths n)

def actualOldMovingScheduledHeldPair432(z:Z):ActualHeldNativePair n m:=
  actualHeldNativeRepairPair L (V z) (U z) (gf z) (gc z) CF CC
    (scheduleFrames CF (gaugeFrame (gf z) (V z)) aF RF rankF
      (fun c=>(keysF c).map (candF z c)) kF)
    (scheduleFrames CC (gaugeFrame (gc z) (U z)) aC RC rankC
      (fun c=>(keysC c).map (candC z c)) kC)
    aF aC d0 χ forest

local notation "P" => actualOldMovingScheduledHeldPair432 L V U gf gc CF CC aF aC d0
  RF RC rankF rankC keysF keysC candF candC kF kC χ forest

theorem actualOldMovingScheduledHeldPairMeasurable432
    (hV:Measurable V)(hU:Measurable U)
    (hgf:∀x,Measurable (fun z=>gf z x))(hgc:∀x,Measurable (fun z=>gc z x))
    (hF:∀c j x,Measurable (fun z=>candF z c j x))
    (hC:∀c j x,Measurable (fun z=>candC z c j x))(hχ:Measurable χ):
    Measurable (fun z=>(P z).Vstar) ∧
      Measurable (fun z=>(P z).Ustar) ∧
      Measurable (fun z=>(P z).Vf) ∧
      Measurable (fun z=>(P z).Vcolumn):=by
  have hf:Measurable (fun z=>(P z).Vstar):=
    actualOldMovingOccupiedReferenceMeasurable432 CF V gf aF RF rankF keysF candF kF hV hgf hF
  have hc:Measurable (fun z=>(P z).Ustar):=
    actualOldMovingOccupiedReferenceMeasurable432 CC U gc aC RC rankC keysC candC kC hU hgc hC
  exact ⟨hf,hc,
    actualOldRepairedFineMeasurable432 L (fun z=>(P z).Ustar) (fun z=>(P z).Vstar)
      forest d0 χ hχ hc hf,
    actualOldRepairedFineMeasurable432 L (fun z=>(P z).Ustar) V forest d0 χ hχ hc hV⟩

end
end Step17Source.Occupied.Marked
