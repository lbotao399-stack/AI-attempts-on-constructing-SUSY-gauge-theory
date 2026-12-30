import RealCoordinate
import RealPartition

/-!
# Reassembling the prescribed law by one vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy
variable {T : Theory} {ι : Type} {ν : Measure ℝ} [IsFiniteMeasure ν]

theorem join [Countable ι] {b : Base T} {s : ι → Set ℝ} (m : ∀ i, MeasurableSet (s i))
    (d : ∀ ⦃i j⦄, i ≠ j → Disjoint (s i) (s j)) (z : ν (⋃ i, s i)ᶜ = 0)
    {x : ι → T.H} (law : ∀ i, marginal b (x i) = ν.restrict (s i)) :
    marginal b (∑' i, x i) = ν := by
  refine same_measure m d (no_leak m d law) z ?_
  intro i
  rw [← restrict_law b (m i), coordinate m d law,law i]

#print axioms GoT.Realization.join
end GoT.Realization
