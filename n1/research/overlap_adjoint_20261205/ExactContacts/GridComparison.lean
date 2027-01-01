import ExactContacts.QuotientError

/-!
# Physical error measured against any fixed positive dominating pair
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

theorem normalized_grid (p : 0 < q) (j : q ≤ 1/2) :
    ∃ K : ℕ, 0 < K ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g F G : GoT.Test},
    SepP X.d [f,g] → ExactContacts.Marked.Profiles X.d F G → F ≠ 0 → G ≠ 0 →
    (∀ x, ‖f x‖ ≤ (F x).re) → (∀ y, ‖g y‖ ≤ (G y).re) →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ l d : ℕ, K*((X.size N)^4+l) ≤ d →
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re / 2 ≤
        finiteVacuum (X.size N) d (P.tr.β i N) ∧
      ‖finitePair X i N f g d - X.pair i N f g‖ ≤
        4*q^((X.size N)^4+l)*‖X.pair i N F G‖ := by
  obtain ⟨K,k,e⟩ := physical_grid p (j.trans (by norm_num))
  refine ⟨K,k,?_⟩
  intro P X f g F G s t u v w h
  filter_upwards [e s t u v] with N r
  intro i a b l d y
  obtain ⟨A,B⟩ := r i a b l d y
  have z := original_pos X i N
  have H := aligned_pair X a
  have U : ‖X.pair i N F G‖ =
      ((X.Z i N * P.tr.a N)^2 * Marked.total X i N F G) /
        (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
    rw [norm_re (pair_nonnegative N H t),pair_value N H t,Complex.ofReal_re]
  have V := (pair_domination N H s t w h).trans_eq U
  have J : q^((X.size N)^4+l) ≤ 1/2 :=
    (pow_le_of_le_one p.le (by linarith)
      (Nat.ne_of_gt (Nat.add_pos_left (pow_pos (NeZero.pos _) _) _))).trans j
  rw [U]
  change ‖numerator X i N (f,g) / Magnetic.vacuum (X.size N) (P.tr.β i N) 0‖ ≤ _ at V
  rw [divisor X i N] at V
  have m := quotient_error z (mul_nonneg (sq_nonneg _) (total_nonnegative i N t))
    (by positivity) J A B V
  rw [←divisor X i N] at m
  exact m

end ExactContacts.Sampling
