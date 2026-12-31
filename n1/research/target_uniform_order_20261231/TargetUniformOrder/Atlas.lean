import TargetUniformOrder.Read

/-! A countable family of ordered tests fixed by the target spaces alone. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

structure Atlas where
  K : ∀ k, ℕ → Set (Sites k)
  test : ∀ k, ℕ → ℕ → TestSpace (Sites k)
  compact : ∀ k j, IsCompact (K k j)
  ordered : ∀ k j, K k j ⊆ TargetReconstruction.ordered k
  covers : ∀ k (T : Set (Sites k)), IsCompact T → T ⊆ TargetReconstruction.ordered k →
    ∃ j, T ⊆ K k j
  supports : ∀ k j i, test k j i ∈ testsOn (K k j)
  dense : ∀ k j, ∀ f ∈ testsOn (K k j), ∀ s : Orders, ∀ ε : ℝ, 0 < ε →
    ∃ i, gauge s (f - test k j i) < ε

theorem atlas_exists : Nonempty Atlas := by
  choose K hK ht using exists_exhaustion
  choose e he hd using fun k j => exists_dense_seq (K k j) (hK k j).1
  exact ⟨⟨K,e,fun k j => (hK k j).1,fun k j => (hK k j).2,ht,he,hd⟩⟩

def atlas : Atlas := Classical.choice atlas_exists

abbrev Probe := Σ k, (Fin k → Paper.Field) × ℕ × ℕ

theorem probes_countable : Countable Probe := inferInstance

theorem Atlas.time (Q : Atlas) (k j i : ℕ) : TimeOrdered (Q.test k j i) :=
  timeOrdered_of_subset (Q.compact k j) (Q.ordered k j) (Q.supports k j i)

end
end TargetReconstruction.UniformOrder
