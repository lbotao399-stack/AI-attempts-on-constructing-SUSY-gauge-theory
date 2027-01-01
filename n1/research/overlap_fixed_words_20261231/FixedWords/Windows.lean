import FixedWords.Price
import LatticeDag.Witness.Limit

/-! The seminorm at a finite cutoff can depend on the period. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeDag.ChargeWitness

/-- The second derivative order is chosen at the fixed period. -/
def Windows (Λ : Fam) {k : ℕ} (V : Fin k → Label) (K : Fin k → Set E4) : Prop :=
  ∃ (A : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ A ∧ ∀ᶠ i in atTop,
    (∀ f, InBox K f → ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop, ‖Λ i N k V f‖ ≤ A * semi s f + η) ∧
    ∃ (C : ℝ) (t : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ f, InBox K f → ‖Λ i N k V f‖ ≤ C * semi t f

theorem Windows.sub {Λ : Fam} {k : ℕ} {V : Fin k → Label} {K : Fin k → Set E4}
    (h : Windows Λ V K) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) :
    Windows (fun i N => Λ (q i) (e N)) V K := by
  obtain ⟨A, s, hA, h⟩ := h
  refine ⟨A, s, hA, (hq.tendsto_atTop.eventually h).mono fun i ⟨h1, C, t, hC, h2⟩ =>
    ⟨fun f hf η hη => he.tendsto_atTop.eventually (h1 f hf η hη), C, t, hC, he.tendsto_atTop.eventually h2⟩⟩

/-- Baire is applied to the unshifted physical multilinear correlations, with their actual finite jets. -/
theorem windows_of_price {tr : Trajectory} {R : Renormalization tr} {k : ℕ} {V : Fin k → Label}
    {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (h : Price (famA R) V K) : Windows (famA R) V K := by
  obtain ⟨A, s, hA, point⟩ := h
  have eqv (j : Fin k) (f : Test) := supp_iff (hK j).isClosed f
  have near := baire (fun j => supp (K j)) (fun j => supp_closed _) (fun i N => corrT R i N V)
    (fun i N => corrT_continuous R i N V) (fun f hf => point.mono fun i hi =>
      ⟨A * semi s f + 1, hi f (fun j => (eqv j _).mp (hf j)) 1 one_pos⟩)
  refine ⟨A, s, hA, ?_⟩
  filter_upwards [point, near] with i hfirst hsecond
  obtain ⟨U, hU, M, hb⟩ := hsecond
  obtain ⟨t, δ, hδ, ht⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).mp hU
  refine ⟨hfirst, (δ⁻¹) ^ k * |M|, t, by positivity, ?_⟩
  filter_upwards [hb] with N hN f hf
  refine scale (fun j => supp (K j)) (corrT R i N V) (t.sup (schwartzSeminormFamily ℂ E4 ℂ)) hδ
    (fun g hg => (hN g fun j => ⟨(hg j).1, ht ?_⟩).trans (le_abs_self M)) f (fun j => (eqv j _).mpr (hf j))
  rw [Seminorm.mem_ball, sub_zero]
  exact (hg j).2

end FixedWords

#print axioms FixedWords.Windows.sub
#print axioms FixedWords.windows_of_price
