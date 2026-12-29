import PeriodicAssignment

/-!
# Finite gluing of independently chosen tests

Each chart has its own uniform envelope before the sum of
assignment suprema is taken. A sign can depend on the chart,
the assignment and even the chosen test.
-/
noncomputable section
open Finset
namespace E07.Review
variable {A Z U V : Type*} [NormedAddCommGroup V]

theorem finite_glue (s : Finset A) (z : Finset Z)
    (w : Z → A → U → V) (f : A → U → V) (cost : Z → ℝ)
    (bounded : ∀ j ∈ z, ∀ i ∈ s, BddAbove (Set.range fun u => ‖w j i u‖))
    (localBound : ∀ j ∈ z,
      ∑ i ∈ s, sSup (Set.range fun u => ‖w j i u‖) ≤ cost j)
    (glue : ∀ i ∈ s, ∀ u, ‖f i u‖ ≤ ∑ j ∈ z, ‖w j i u‖) :
    ∑ i ∈ s, sSup (Set.range fun u => ‖f i u‖) ≤ ∑ j ∈ z, cost j := by
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ z, sSup (Set.range fun u => ‖w j i u‖)) ?_ ?_
  · refine sum_le_sum fun i hi => Real.sSup_le ?_ ?_
    · rintro _ ⟨u,rfl⟩
      exact (glue i hi u).trans (sum_le_sum fun j hj =>
        le_csSup (bounded j hj i hi) (Set.mem_range_self u))
    · refine sum_nonneg fun j _ => Real.sSup_nonneg ?_
      rintro _ ⟨u,rfl⟩
      exact norm_nonneg _
  · rw [sum_comm]
    exact sum_le_sum localBound

#print axioms E07.Review.finite_glue
end E07.Review
