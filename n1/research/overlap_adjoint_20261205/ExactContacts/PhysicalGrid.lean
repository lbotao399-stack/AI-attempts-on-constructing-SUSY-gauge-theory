import ExactContacts.GridError

/-!
# Simultaneous relative precision on the two unnormalized physical integrals
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

theorem physical_grid (p : 0 < q) (j : q ≤ 1) :
    ∃ K : ℕ, 0 < K ∧
    ∀ {P : Programme} {X : Xi.Auxiliary P} {f g F G : GoT.Test},
    SepP X.d [f,g] → ExactContacts.Marked.Profiles X.d F G → F ≠ 0 → G ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ l d : ℕ, K*((X.size N)^4+l) ≤ d →
      let Z := (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re
      |finiteVacuum (X.size N) d (P.tr.β i N) - Z| ≤ q^((X.size N)^4+l)*Z ∧
      ‖finiteNumerator X i N f g d - numerator X i N (f,g)‖ ≤
        q^((X.size N)^4+l)*((X.Z i N * P.tr.a N)^2 * Marked.total X i N F G) := by
  obtain ⟨C,c,B,a⟩ := Radial.p_ratio
  obtain ⟨D,u,y⟩ := Radial.pair_ratio
  let R := max C (coverPrice*D)
  have w : 1 ≤ R := c.trans (le_max_left _ _)
  obtain ⟨z,v,h⟩ := allocate p j w
  obtain ⟨K,k,t⟩ := finite_grid z v
  refine ⟨K,k,?_⟩
  intro P X f g F G s r x₁ x₂
  filter_upwards [(size_tends X).eventually (eventually_ge_atTop B),
    y r x₁ x₂, tests_late X f g] with N m b o
  intro i e g₀ l d g₁
  have X₀ := (le_max_right _ _).trans
    (a (X.lattice N) m _ (P.tr.β_nonneg i N) g₀)
  have X₁ := (le_max_right _ _).trans (b i e g₀)
  have M : 0 ≤ (∫ U, Magnetic.gaugeDensity (P.tr.β i N) U ∂linkMeasure (X.size N)) :=
    integral_nonneg (Recon.Flux.density_nonneg _)
  obtain ⟨y₀,y₁⟩ := t (X.lattice N) (P.tr.β i N) l d g₁
  have L := h ((X.size N)^4) l
  have U₀ := discount M X₀ c (show 1*C ≤ R by rw [one_mul]; exact le_max_left _ _)
    zero_le_one (by positivity) L
  rw [one_pow,one_mul] at U₀
  refine ⟨y₀.trans U₀,?_⟩
  have U₁ := discount M X₁ u (show coverPrice*D ≤ R from le_max_right _ _)
    (zero_le_one.trans cover_ge) (by positivity) L
  exact (numerator_cost s e (by positivity) y₁ o).trans
    ((mul_le_mul_of_nonneg_left U₁ (sq_nonneg _)).trans_eq (mul_left_comm _ _ _))

end ExactContacts.Sampling
