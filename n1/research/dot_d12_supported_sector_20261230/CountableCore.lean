import Mathlib.MeasureTheory.Measure.Support

open Set MeasureTheory
namespace DotD12Common
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [TopologicalSpace Y]
open scoped ENNReal

/-- The countable compact intersection in the supported-sector construction.
Each individual compact approximation is supplied by the upstream Lusin step.
The measure loss is controlled by the sum, without any independence. -/
theorem countable_compact_core (μ : Measure X) (K : Set X)
    (A : ℕ → Set X) (ε : ℕ → ℝ≥0∞) (a : ℝ≥0∞)
    (f : ℕ → X → Y)
    (hK : IsCompact K) (hA : ∀ n, IsClosed (A n))
    (hloss : ∀ n, μ (K \ A n) ≤ ε n)
    (hbudget : a + ∑' n, ε n < μ K)
    (hcont : ∀ n, ContinuousOn (f n) (A n)) :
    ∃ S : Set X, IsCompact S ∧ S ⊆ K ∧ a < μ S ∧
      (∀ n, ContinuousOn (f n) S) := by
  let S := K ∩ ⋂ n, A n
  have hSK : S ⊆ K := inter_subset_left
  have hSA : ∀ n, S ⊆ A n := fun n => inter_subset_right.trans (iInter_subset A n)
  have hS : IsCompact S := hK.of_isClosed_subset
    (hK.isClosed.inter (isClosed_iInter hA)) hSK
  have hcover : K ⊆ S ∪ ⋃ n, K \ A n := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Or.inl hs
    · right
      have hnot : ¬ ∀ n, x ∈ A n := by
        intro h
        exact hs ⟨hx, mem_iInter.2 h⟩
      push Not at hnot
      obtain ⟨n, hn⟩ := hnot
      exact mem_iUnion.2 ⟨n, hx, hn⟩
  have hμ : μ K ≤ μ S + ∑' n, ε n := calc
    μ K ≤ μ (S ∪ ⋃ n, K \ A n) := measure_mono hcover
    _ ≤ μ S + μ (⋃ n, K \ A n) := measure_union_le _ _
    _ ≤ μ S + ∑' n, μ (K \ A n) :=
      add_le_add (le_refl _) (measure_iUnion_le _)
    _ ≤ μ S + ∑' n, ε n := add_le_add (le_refl _) (ENNReal.tsum_le_tsum hloss)
  have hmass : a < μ S := by
    by_contra! hn
    exact (not_lt_of_ge (hμ.trans (add_le_add hn (le_refl _)))) hbudget
  exact ⟨S, hS, hSK, hmass, fun n => (hcont n).mono (hSA n)⟩

end DotD12Common
#print axioms DotD12Common.countable_compact_core
