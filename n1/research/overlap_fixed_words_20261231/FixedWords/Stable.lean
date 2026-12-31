import FixedWords.Ball
import LatticeDag.Split.Fields.Two

/-! Fixed words in reflection and in two balls. Adapted from Refl1 (132–155) and Two (31–41). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Split LatticeGap.Xi LatticeDag.Xi LatticeDag.FieldNodes

variable {tr : Trajectory} {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem generating (hA : Basis R z D) {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) (k : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ᶠ i in atTop, (∀ w, GW 𝓥 k ρ ε w → ∃ K, ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K) ∧
      ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → Tendsto (fun N => wordVal R z i N w - wordVal D.R D.z i N w) atTop (𝓝 0) := by
  obtain ⟨K, r, hK, h⟩ := word_limit hA.grid hA.conventions hA.translation hA.reflection hA.each hA.mass 𝓥 h𝓥.gen h𝓥.refl k ρ ε hε
  obtain ⟨r', h'⟩ := hA.mass 𝓥 k ρ ε h𝓥.gen hε
  refine ⟨max r r', ?_⟩
  filter_upwards [h, h'] with i h h'
  constructor
  · intro w hw
    refine ⟨‖(w.map fun p => (size (max r r') p.2 : ℂ)).prod‖ * (K + 1), ?_⟩
    have hu := hw.unit (max r r')
    filter_upwards [h _ (hu.mono (le_max_left _ _) subset_rfl), h' 1 one_pos] with N h1 h2
    rw [wordVal_unit (hA.conventions.linear) (max r r'), norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 := h2 _ (hu.mono (le_max_right _ _) subset_rfl)
    have := norm_sub_le (wordVal R z i N (w.map (unitM (max r r')))) (wordVal R z i N (w.map (unitM (max r r'))) - wordVal D.R D.z i N (w.map (unitM (max r r'))))
    rw [sub_sub_cancel] at this
    linarith
  · intro w hw
    refine Metric.tendsto_atTop'.2 fun η hη => ?_
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h' (η / 2) (half_pos hη))
    refine ⟨n, fun N hN => ?_⟩
    rw [dist_zero_right]
    linarith [hn N hN.le w (hw.mono (le_max_right _ _) subset_rfl)]

theorem plain_ball (hA : Basis R z D) {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) (k : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K := by
  obtain ⟨K, r, hK, h⟩ := word_limit hA.grid hA.conventions hA.translation hA.reflection hA.each hA.mass 𝓥 h𝓥.gen h𝓥.refl k ρ ε hε
  obtain ⟨r', h'⟩ := hA.mass 𝓥 k ρ ε h𝓥.gen hε
  refine ⟨K + 1, max r r', by linarith, ?_⟩
  filter_upwards [h, h'] with i h h' w hw
  filter_upwards [h _ (hw.mono (le_max_left _ _) subset_rfl), h' 1 one_pos] with N h1 h2
  have h2 := h2 _ (hw.mono (le_max_right _ _) subset_rfl)
  have := norm_sub_le (wordVal R z i N w) (wordVal R z i N w - wordVal D.R D.z i N w)
  rw [sub_sub_cancel] at this
  linarith

end FixedWords

#print axioms FixedWords.generating
#print axioms FixedWords.plain_ball
