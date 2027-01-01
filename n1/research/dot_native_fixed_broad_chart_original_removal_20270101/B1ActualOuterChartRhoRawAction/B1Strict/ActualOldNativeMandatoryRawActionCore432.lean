import OriginalActualEnergyOccurrence851
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {F B C K A H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [DecidableEq C]
def actualOldNativeMandatoryRawAction432(D:H→Rows F B C K)(w:H→ℝ):ℝ:=
  ∑h:H,w h*(∑l:RawRow F B C K,rawValue (D h) l)
def actualOldNativeMandatoryAffineAction432(selected:H→A→Bool)(f:H→A→ℝ):ℝ:=
  ∑h:H,∑a:A,if selected h a then (f h a)^2/2 else 0
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryRawAction432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryAffineAction432
