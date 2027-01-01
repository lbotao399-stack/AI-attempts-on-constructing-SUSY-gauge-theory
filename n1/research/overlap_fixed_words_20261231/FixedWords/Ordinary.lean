import FixedWords.Price
import FixedWords.Ball

/-! Restore the actual mean in the first estimate of LatticeDag.Split.Fields.ABound (lines 146–200). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split

theorem price_gen {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (h : Basis R z D) {k : ℕ}
    (V : Fin k → Label) (hV : ∀ j, V j ∈ D.G) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (hd : ∀ i j, i < j → Disjoint (K i) (K j)) :
    Price (famA R) V K := by
  classical
  obtain ⟨ρ, ε, hε, hb, hs⟩ := box_margin hK hd
  choose 𝓦 h1 h2 h3 using fun j => h.conventions.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  obtain ⟨M, r, hM, h⟩ := word_limit h.grid h.conventions h.translation h.reflection h.each h.mass 𝓥
    (fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj)
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) k ρ ε hε
  have unit : ∀ f, InBox K f → ∀ δ, 0 < δ → ∃ g : Fin k → Test, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (word V g) ∧
      ∀ i N, ‖R.corr i N V f‖ = (∏ j, ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j) + δ)) * ‖R.corr i N V g‖ := by
    intro f hf δ hδ
    obtain ⟨g, hg, hg1, hc⟩ := unit_of_box (tr := tr) r f hδ
    refine ⟨g, ⟨by simp [BoundsSplit.word], fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_⟩, fun i N => hc R i N V⟩
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hV𝓥 j
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact (hg j).trans ((hf j).trans (hb j))
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp; exact hg1 j
    · unfold BoundsSplit.word
      rw [List.pairwise_ofFn]
      exact fun i j l x hx y hy => hs i j l x (hf i (hg i hx)) y (hf j (hg j hy))
  refine ⟨M * (1 + M) ^ k, norms r, by positivity, ?_⟩
  filter_upwards [h] with i hp
  intro f hf η hη
  obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (M * (1 + M) ^ k) hη
  obtain ⟨g, hw, hc⟩ := unit f hf δ hδ
  have : ∀ᶠ N in atTop, ∀ s ∈ (word V g).sublists.toFinset, ‖wordVal R z i N s‖ ≤ M :=
    (Finset.eventually_all _).2 fun s hs => hp s (hw.sublist (List.mem_sublists.1 (List.mem_toFinset.1 hs)))
  filter_upwards [this] with N hN
  have := corr_le R z i N V g hM fun s hs => hN s (List.mem_toFinset.2 (List.mem_sublists.2 hs))
  rw [famA, hc]
  refine le_trans ?_ hle
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)

/-- **The estimate for A**, on every box with disjoint compact sides. OA Schedule limits §1, second item. -/
theorem price_A {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (h : Basis R z D) {k : ℕ}
    (V : Fin k → Label) {K : Fin k → Set E4} (hK : ∀ j, IsCompact (K j)) (hd : ∀ i j, i < j → Disjoint (K i) (K j)) :
    Price (famA R) V K :=
  price_all (multiA R) h.conventions.span (fun V hV => price_gen h V hV hK hd) V

end FixedWords

#print axioms FixedWords.price_gen
#print axioms FixedWords.price_A
