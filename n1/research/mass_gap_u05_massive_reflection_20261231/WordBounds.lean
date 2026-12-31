import MassBridge.ContactPrice

/-! Adapt LatticeDag.BoundsSplit.word_bounds at the actual mass, comparing contacts only on a fixed physical ball and for fixed lengths. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}

def TransferBound (D : Notes tr) (F : ℕ → ℕ → Word → ℂ) : Prop :=
  ∀ (𝓥 : Finset Label) (k : ℕ) (ρ ε : ℝ), (∀ V ∈ 𝓥, V ∈ D.G) → 0 < ε →
    ∃ (r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ w,
      UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖F i N w - massWord D i N w‖ ≤ C

theorem priced_bounds (F : ℕ → ℕ → Word → ℂ) {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : MassTranslation D) (hP : PairPositive D) (hF : FilledMass D)
    (hM : TransferBound D F) (𝓥 : Finset Label) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥)
    (k : ℕ) (ρ ε : ℝ) (hε : 0 < ε) : ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖F i N w‖ ≤ K) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ N in atTop, ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖F i N w‖ ≤ K' := by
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
  obtain ⟨K, r, hK, h1⟩ := ordered_cell ha hC hT hP hF 𝓥 k m δ h𝓥 hθ hm0 hδ
  obtain ⟨K₂, r₂, hK₂, h2⟩ := hF 𝓥 k m δ h𝓥 hm0 hδ
  obtain ⟨r₃, C, hC₀, h3⟩ := hM 𝓥 k ρ ε h𝓥 hε
  refine ⟨K + 1 + C, max r (max r₂ r₃), by linarith, ?_⟩
  filter_upwards [hcells, h1, h2, h3, hT, tr.side_lim.eventually_gt_atTop 0] with i hi h1 h2 h3 hT hpos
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
      massWord D i N (w.map (shiftM v)) = massWord D i N w := by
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
  constructor
  · intro w hw
    have hw1 := hw.weaken (le_max_left _ _) le_rfl subset_rfl
    have hw3 := hw.weaken ((le_max_right _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    filter_upwards [h1 H hH1 hH _ (move hw1), same, h3] with N g1 g2 g3
    rw [g2 hw1] at g1
    have := norm_add_le (F i N w - massWord D i N w) (massWord D i N w)
    rw [sub_add_cancel] at this
    linarith [g3 w hw3]
  · refine ⟨K₂ ^ (2 * H) ^ 4 + C, by positivity, ?_⟩
    filter_upwards [h2 H hH, same, h3] with N g1 g2 g3 w hw
    have hw2 := hw.weaken ((le_max_left _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    have hw3 := hw.weaken ((le_max_right _ _).trans (le_max_right _ _)) le_rfl subset_rfl
    have h0 : ({0} : Finset (Fin 4 → ℤ)) ⊆ grid H := by
      intro n hn
      rw [Finset.mem_singleton.1 hn]
      refine mem_box.2 fun ν => ?_
      push_cast; simp only [Pi.zero_apply]; omega
    have g1 := g1 _ ((Filled.one (move hw2)).mono h0)
    rw [g2 hw2] at g1
    have := norm_add_le (F i N w - massWord D i N w) (massWord D i N w)
    rw [sub_add_cancel] at this
    linarith [g3 w hw3]

theorem active_word_bounds {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : MassTranslation D) (hP : PairPositive D) (hF : FilledMass D)
    (hM : Price R z D) (𝓥 : Finset Label) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥)
    (k : ℕ) (ρ ε : ℝ) (hε : 0 < ε) : ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖wordVal R z i N w‖ ≤ K) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ N in atTop, ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖wordVal R z i N w‖ ≤ K' :=
  priced_bounds (wordVal R z) hG hC hT hP hF hM 𝓥 h𝓥 hθ k ρ ε hε

theorem ordered_word_bounds {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : MassTranslation D) (hP : PairPositive D) (hF : FilledMass D)
    (𝓥 : Finset Label) (h𝓥 : ∀ V ∈ 𝓥, V ∈ D.G) (hθ : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥)
    (k : ℕ) (ρ ε : ℝ) (hε : 0 < ε) : ∃ (K : ℝ) (r : ℕ), 0 ≤ K ∧ ∀ᶠ i in atTop,
      (∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → ∀ᶠ N in atTop, ‖massWord D i N w‖ ≤ K) ∧
      ∃ K' : ℝ, 0 ≤ K' ∧ ∀ᶠ N in atTop, ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w →
        ‖massWord D i N w‖ ≤ K' := by
  refine priced_bounds (massWord D) hG hC hT hP hF ?_ 𝓥 h𝓥 hθ k ρ ε hε
  intro A j t a _ _
  refine ⟨0,0,le_rfl,?_⟩
  exact Eventually.of_forall fun i => Eventually.of_forall fun N w _ => by simp

#print axioms MassBridge.TransferBound
#print axioms MassBridge.priced_bounds
#print axioms MassBridge.active_word_bounds
#print axioms MassBridge.ordered_word_bounds

end MassBridge
end
