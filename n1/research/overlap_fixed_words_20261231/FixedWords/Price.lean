import LatticeDag.Split.Fields.ABound

/-! The pointwise half of LatticeDag.Split.Fields.ABound, lines 55–103. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split

/-- The same order controls all periods once the test has been fixed. -/
def Price (Λ : Fam) {k : ℕ} (V : Fin k → Label) (K : Fin k → Set E4) : Prop :=
  ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
    ∀ f, InBox K f → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖Λ i N k V f‖ ≤ A * semi s f + η

theorem Price.zero {Λ : Fam} {k : ℕ} {V : Fin k → Label} {K : Fin k → Set E4} (h : ∀ i N f, Λ i N k V f = 0) : Price Λ V K :=
  ⟨0, ∅, le_rfl, Eventually.of_forall fun i f _ η hη => Eventually.of_forall fun N => by rw [h, norm_zero]; linarith⟩

theorem Price.add {Λ : Fam} {k : ℕ} {V V' W : Fin k → Label} {K : Fin k → Set E4} (hx : Price Λ V K) (hy : Price Λ V' K)
    (e : ∀ i N f, Λ i N k W f = Λ i N k V f + Λ i N k V' f) : Price Λ W K := by
  classical
  obtain ⟨A, s, hA, hx⟩ := hx
  obtain ⟨A', s', hA', hy⟩ := hy
  refine ⟨A + A', s ∪ s', add_nonneg hA hA', ?_⟩
  filter_upwards [hx, hy] with i hx hy
  have m1 := fun f : Fin k → Test => semi_mono (Finset.subset_union_left (s₁ := s) (s₂ := s')) f
  have m2 := fun f : Fin k → Test => semi_mono (Finset.subset_union_right (s₁ := s) (s₂ := s')) f
  intro f hf η hη
  filter_upwards [hx f hf (η / 2) (by positivity), hy f hf (η / 2) (by positivity)] with N h1 h2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith [mul_le_mul_of_nonneg_left (m1 f) hA, mul_le_mul_of_nonneg_left (m2 f) hA']

theorem Price.smul {Λ : Fam} {k : ℕ} {V W : Fin k → Label} {K : Fin k → Set E4} (hx : Price Λ V K) (c : ℂ)
    (e : ∀ i N f, Λ i N k W f = c * Λ i N k V f) : Price Λ W K := by
  obtain ⟨A, s, hA, hx⟩ := hx
  refine ⟨‖c‖ * A, s, by positivity, ?_⟩
  filter_upwards [hx] with i hx
  intro f hf η hη
  filter_upwards [hx f hf (η / (‖c‖ + 1)) (by positivity)] with N h1
  rw [e, norm_mul]
  have h2 : ‖c‖ * (η / (‖c‖ + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg c]
  nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg c)]

/-- It is enough to have the bound for labels from a spanning set. -/
theorem price_all {Λ : Fam} (hM : Multi Λ) {G : Set Label} (hG : Submodule.span ℂ G = ⊤) {k : ℕ} {K : Fin k → Set E4}
    (h : ∀ V : Fin k → Label, (∀ j, V j ∈ G) → Price Λ V K) (V : Fin k → Label) : Price Λ V K := by
  classical
  refine multi_ind (fun V => Price Λ V K) G hG h ?_ ?_ ?_ V
  · exact fun V a => Price.zero fun i N f => hM.zeroL i N k V f a
  · exact fun V a x y hx hy => Price.add hx hy fun i N f => hM.addL i N k V f a x y
  · exact fun V a c x hx => Price.smul hx c fun i N f => hM.smulL i N k V f a c x

end FixedWords

#print axioms FixedWords.Price.zero
#print axioms FixedWords.Price.add
#print axioms FixedWords.Price.smul
#print axioms FixedWords.price_all
