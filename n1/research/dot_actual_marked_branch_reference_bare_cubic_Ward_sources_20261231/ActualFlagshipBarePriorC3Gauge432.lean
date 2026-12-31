import ActualFlagshipBareJointP3Physical432
import ActualOrdinaryJointPhysicalGaugeRows432

/-! The complete actual incoming C3 gauge-slot derivative. This
uses each literal stored based plaquette occurrence, not an
unproved Ward assumption on the prior cubic array. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
variable {N : ℕ+}

theorem actualClassicalC3PlaquettePathClosed432
    (r:ActualOrdinaryClassicalC3Record N)(j:Fin 3):
    actualOccupiedPaperRouteEnd (actualClassicalC3PlaquetteRoot r j)
      (actualClassicalC3PlaquettePath r j)=actualClassicalC3PlaquetteRoot r j:=by
  simp [actualClassicalC3PlaquettePath,actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd]
  abel

theorem actualClassicalC3LinearSlotGauge432
    (r:ActualOrdinaryClassicalC3Record N)(u:ActualJointGaugeSite432 N→ℝ)
    (j c:Fin 3):
    actualClassicalC3LinearSlot r (actualOrdinaryJointRfine432 u) j c=0:=by
  unfold actualClassicalC3LinearSlot
  rw [actualOrdinaryRfinePathTelescopes432,actualClassicalC3PlaquettePathClosed432,sub_self]

/-- Each numbered derivative assignment to a prior curvature slot
vanishes separately at the true fine gauge direction. No
interchange of derivative and countable sum is used in this leaf. -/
theorem actualClassicalC3ForceCompleteGauge432 {Key:Type}
    (record:Key→ActualOrdinaryClassicalC3Record N)(A:FirstStationaryPotential N)
    (u:ActualJointGaugeSite432 N→ℝ):
    actualOrdinaryClassicalC3ForceComplete record A (actualOrdinaryJointRfine432 u)=0:=by
  unfold actualOrdinaryClassicalC3ForceComplete
  simp [actualClassicalC3LinearSlotGauge432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualClassicalC3ForceCompleteGauge432
