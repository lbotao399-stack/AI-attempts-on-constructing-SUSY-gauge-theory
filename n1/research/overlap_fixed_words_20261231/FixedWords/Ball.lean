import FixedWords.Filling
import FixedWords.Chess

/-! First conclusion of LatticeDag.Bounds.word_bounds, lines 1187–1252. The finite-cutoff conclusion is handled separately. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

variable {tr : Trajectory}

theorem word_limit {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : GridTranslation D) (hP : ReflectionPositive D) (hF : EachFilling D)
    (hM : MassComparison R z D) (𝓥 : Finset Label) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥)
    (k : ℕ) (ρ ε : ℝ) (hε : 0 < ε) : ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop,
      ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖wordVal R z i N w‖ ≤ K := by
  obtain ⟨m, hm, hcells⟩ := hG.cells (max ρ 0 + 1)
  have ha := hG.pos
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; have := le_max_right ρ 0; simp at hm; linarith
    · exact h
  have hρ : ρ + 1 < m * D.a₀ := lt_of_le_of_lt (by linarith [le_max_left ρ 0]) hm
  set δ := min ε 1 with hδd
  have hδ : 0 < δ := lt_min hε one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨K, r, hK, h1⟩ := cell_limit_at_word ha hC hT hP hF 𝓥 k m δ h𝓥 hθ hm0 hδ
  obtain ⟨r₃, h3⟩ := hM 𝓥 k ρ ε h𝓥 hε
  refine ⟨K + 1 + 1, max r r₃, by linarith, ?_⟩
  filter_upwards [hcells, h1, h3, hT, tr.side_lim.eventually_gt_atTop 0] with i hi h1 h3 hT hpos
  obtain ⟨H, hH⟩ := hi
  have hH1 : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · subst h; rw [hH] at hpos; simp at hpos
    · exact h
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hbig : 2 * (m * D.a₀) ≤ tr.side i / 2 := by rw [hH]; nlinarith [mul_pos (show (0 : ℝ) < m by exact_mod_cast hm0) ha]
  let v : E4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * ((fun _ => (m : ℤ) : Fin 4 → ℤ) μ : ℝ)
  have hv : ∀ μ, v μ = m * D.a₀ := fun μ => by simp [v, mul_comm]
  have hball : ∀ x : E4, x ∈ Metric.closedBall (0 : E4) ρ → ∀ μ, |x μ| ≤ ρ := fun x hx μ => by
    have := PiLp.norm_apply_le x μ
    rw [Real.norm_eq_abs] at this
    exact this.trans (by simpa using hx)
  -- the word is moved into the cell 0
  have move : ∀ {r' w}, UnitWord 𝓥 k r' ε (Metric.closedBall 0 ρ) w →
      UnitWord 𝓥 k r' δ (cell (2 * m * D.a₀) δ 0) (w.map (shiftM v)) := fun {r' w} hw =>
    (hw.weaken le_rfl (min_le_left _ _) subset_rfl).shift v fun x hx μ => by
      have := abs_le.1 (hball _ hx μ)
      rw [PiLp.sub_apply, hv] at this
      simp only [Pi.zero_apply, Int.cast_zero]
      constructor <;> linarith [this.1, this.2]
  have htr := hT 𝓥 δ (fun _ => m) h𝓥 hδ
  have same : ∀ᶠ N in atTop, ∀ {r' w}, UnitWord 𝓥 k r' ε (Metric.closedBall 0 ρ) w →
      wordVal D.R D.z i N (w.map (shiftM v)) = wordVal D.R D.z i N w := by
    filter_upwards [htr] with N h r' w hw
    refine h w hw.label (fun p hp x hx μ => ?_) fun p hp x hx μ => ?_
    · have := hball x (hw.supp p hp hx) μ
      linarith
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := abs_le.1 (hball _ (hw.supp q hq (shiftT_supp hx)) μ)
      rw [PiLp.sub_apply, show ((WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ => D.a₀ * ((fun _ => (m : ℤ) : Fin 4 → ℤ) μ : ℝ)) μ
        = m * D.a₀ from hv μ] at this
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
  have h3 := h3 1 one_pos
  intro w hw
  have hw1 := hw.weaken (le_max_left _ _) le_rfl subset_rfl
  have hw3 := hw.weaken (le_max_right _ _) le_rfl subset_rfl
  filter_upwards [h1 H hH1 hH _ (move hw1), same, h3] with N g1 g2 g3
  rw [g2 hw1] at g1
  have := norm_add_le (wordVal R z i N w - wordVal D.R D.z i N w) (wordVal D.R D.z i N w)
  rw [sub_add_cancel] at this
  linarith [g3 w hw3]

end FixedWords

#print axioms FixedWords.word_limit
