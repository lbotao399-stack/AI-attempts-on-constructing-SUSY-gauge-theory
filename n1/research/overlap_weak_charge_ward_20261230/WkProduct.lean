import WkClock

/-!
# Any normalized product sequence with increasing margin gives a causal plateau
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem product_sequence (J : T.L) (Q : Module.End ℂ T.U.smooth)
    {τ r : ℕ → ℝ} (m : Tendsto (fun n => r n - τ n) atTop atTop)
    (f : ℕ → Test) (η : ℕ → ℝ → ℂ)
    (c : ∀ n, HasCompactSupport (f n)) (u : ∀ n, ContDiff ℝ ∞ (η n))
    (b : ∀ n, tsupport (η n) ⊆ Set.Icc (-(τ n)) (τ n))
    (i : ∀ n, (∫ t, η n t) = 1)
    (h : ∀ n, ∃ χ : (Fin 3 → ℝ) → ℂ,
      (∀ x, f n x = η n (x 0) * χ (fun j => x j.succ)) ∧
      ∀ y : Fin 3 → ℝ, ∑ j, y j ^ 2 ≤ (r n) ^ 2 → χ y = 1)
    (q : MatrixLimit T (fun n => T.field J (f n)) Q) : Channel T J Q := by
  refine ⟨_,f,η,m,fun n => ⟨c n,u n,isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) (b n),i n,?_⟩,q⟩
  obtain ⟨χ,e,a⟩ := h n
  have z (t : ℝ) (l : τ n < |t|) : η n t = 0 := by
    by_contra p
    exact (not_le.mpr l) (abs_le.mpr (b n (subset_tsupport _ p)))
  refine slab_plateau (τ := τ n) (r := r n) ?_ ?_ z (by linarith)
  · intro x hx
    rw [e,z _ hx,zero_mul]
  · intro x hx
    rw [e,a _ hx,mul_one]

#print axioms WeakWard.product_sequence
end WeakWard
