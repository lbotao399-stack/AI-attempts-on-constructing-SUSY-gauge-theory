import MagneticVacuum.Menu

/-! One lower bound on a ratio of weighted original readings per period block. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

/-- Averages may mix periods within a finite block and mix tests within a fixed list.
No interchange of the original gauge integrals and the choice of weights is used. -/
theorem signal_of_averages {X : Auxiliary P} {A : Finset (Test × Test)} {b : ℝ}
    (hb : 0 < b) (sep : ∀ t ∈ A, SepP X.d [t.1,t.2])
    (W : ℕ → Finset ℕ) (esc : ∀ j, ∀ i ∈ W j, j ≤ i)
    (h : ∀ k m : ℕ, ∃ N ≥ m, ∀ j ≤ k, ∃ w : ℕ × (Test × Test) → ℝ,
      (∀ z ∈ W j ×ˢ A, 0 ≤ w z) ∧ (∃ z ∈ W j ×ˢ A, 0 < w z) ∧
      b * (∑ z ∈ W j ×ˢ A, w z * (Magnetic.vacuum (X.size N) (P.tr.β z.1 N) 0).re) ≤
        ∑ z ∈ W j ×ˢ A, w z * ‖numerator X z.1 N z.2‖) : Signal X := by
  refine signal_of_menu hb sep ⟨W, esc, fun k m => ?_⟩
  obtain ⟨N, hm, high⟩ := h k m
  refine ⟨N, hm, fun j hj => ?_⟩
  obtain ⟨w, nonneg, ⟨z, hz, pos⟩, high'⟩ := high j hj
  by_contra bad
  have low (t) (ht : t ∈ W j ×ˢ A) : ‖numerator X t.1 N t.2‖ <
      b * (Magnetic.vacuum (X.size N) (P.tr.β t.1 N) 0).re := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp ht
    exact lt_of_not_ge fun hu => bad ⟨t.1, h₁, t.2, h₂, hu⟩
  apply (not_lt.mpr high')
  rw [Finset.mul_sum]
  refine Finset.sum_lt_sum (fun t ht => ?_) ⟨z, hz, ?_⟩
  · rw [mul_left_comm b]
    exact mul_le_mul_of_nonneg_left (low t ht).le (nonneg t ht)
  · rw [mul_left_comm b]
    exact mul_lt_mul_of_pos_left (low z hz) pos

end MagneticVacuum

#print axioms MagneticVacuum.signal_of_averages
