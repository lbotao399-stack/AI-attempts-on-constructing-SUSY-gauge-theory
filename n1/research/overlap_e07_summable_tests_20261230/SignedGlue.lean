import FiniteGlue

/-!
# Finite sums with signed coefficients

Signs may be complex contractions. Boundedness of each separate range
is proved from the common estimate, before moving the supremum.
-/
noncomputable section
open Finset
namespace E07.Review
variable {A Z U V X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem signed_glue (s : Finset A) (z : Finset Z)
    (w : Z → A → U → V) (d : Z → A → U → ℂ) (cost : Z → ℝ)
    (bounded : ∀ j ∈ z, ∀ i ∈ s, BddAbove (Set.range fun u => ‖w j i u‖))
    (sign : ∀ j ∈ z, ∀ i ∈ s, ∀ u, ‖d j i u‖ ≤ 1)
    (localBound : ∀ j ∈ z,
      ∑ i ∈ s, sSup (Set.range fun u => ‖w j i u‖) ≤ cost j) :
    ∑ i ∈ s, sSup (Set.range fun u => ‖∑ j ∈ z, d j i u • w j i u‖)
      ≤ ∑ j ∈ z, cost j := by
  refine finite_glue s z w (fun i u => ∑ j ∈ z, d j i u • w j i u)
    cost bounded localBound (fun i hi u => ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (sign j hj i hi u)

theorem separate_bounded (s : Finset A) (T : A → X →ₗ[ℂ] V)
    (x : U → X) {C b : ℝ} (bnd : ∀ u, ‖x u‖ ≤ C) (hb : 0 ≤ b)
    (common : ∀ y, ∑ i ∈ s, ‖T i y‖ ≤ b * ‖y‖)
    (i : A) (hi : i ∈ s) : BddAbove (Set.range fun u => ‖T i (x u)‖) := by
  refine ⟨b*C,?_⟩
  rintro _ ⟨u,rfl⟩
  have L : ‖T i (x u)‖ ≤ ∑ k ∈ s, ‖T k (x u)‖ :=
    single_le_sum (f := fun k => ‖T k (x u)‖) (fun _ _ => norm_nonneg _) hi
  exact L.trans ((common _).trans (mul_le_mul_of_nonneg_left (bnd _) hb))

#print axioms E07.Review.signed_glue
#print axioms E07.Review.separate_bounded
end E07.Review
