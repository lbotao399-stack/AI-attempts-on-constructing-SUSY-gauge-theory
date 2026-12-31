import TargetProductPeriods.SmallOrders
import TargetProductPeriods.RawEquivalence

/-! On centered rows, common order needs to be checked only on even-parity words of length at least two. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {D : Box k} {u : Factors k} {P : Path c N a β Z}

theorem marked_orders_iff (P : Path c N a β Z) (hs : CenteredRows N c) :
    MarkedOrders P ↔ ProductEstimates c N a β Z := by
  refine ⟨fun h k l D hD => ?_,fun h k _ l _ D hD => (raw_order_iff P hD).mpr (h k l D hD)⟩
  rcases k with _ | (_ | k)
  · exact empty_order P hD l
  · exact vanishing_order P hD (hs.mono fun _ hm => hm.mono fun _ hn _ =>
      physical_single _ P.cutoff hn _ _)
  by_cases hw : wordSign l = 1
  · exact (raw_order_iff P hD).mp (h _ (by omega) l hw D hD)
  · exact vanishing_order P hD (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ =>
      odd_physical _ c l hw _)

end
end TargetReconstruction.UniformOrder
