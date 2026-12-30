import OsSLTopology
import OsColumnContinuous
import OsColumnInverse

/-!
# A global coordinate system and local path connectedness for SL(2,C)
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


def columnChart : SL2 ≃ₜ available where
  toFun := encode
  invFun := completeColumn
  left_inv := complete_encode
  right_inv := encode_complete
  continuous_toFun := continuous_encode
  continuous_invFun := continuous_complete

theorem sl_local : LocPathConnectedSpace SL2 := by
  letI := open_available.locPathConnectedSpace
  exact columnChart.isOpenEmbedding.locPathConnectedSpace

theorem sl_topology : TopologicalSLClaim := ⟨sl_group,sl_local⟩

theorem sl_transfer (h : SimplyConnectedSpace available) : SimplyConnectedSpace SL2 := by
  let e : ContinuousMap.HomotopyEquiv (TopCat.of SL2) (TopCat.of available) := columnChart.toHomotopyEquiv
  exact ⟨⟨(FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).trans
    h.equiv_unit.some⟩⟩

#print axioms OsReflection.columnChart
#print axioms OsReflection.sl_local
#print axioms OsReflection.sl_topology
#print axioms OsReflection.sl_transfer
end OsReflection
