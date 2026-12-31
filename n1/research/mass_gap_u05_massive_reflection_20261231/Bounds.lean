import MassBridge.WordBounds

/-! Apply the normalization argument of LatticeDag.BoundsSplit.both_G to the massive cell inequality. Extend the bounds to all labels by multilinearity. -/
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

theorem massive_generators {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : MassTranslation D) (hP : PairPositive D) (hF : FilledMass D)
    (hM : Price R z D) {k : ℕ} (V : Fin k → Label) (hV : ∀ j, V j ∈ D.G) : Both R V := by
  classical
  intro ρ ε hε
  choose 𝓦 h1 h2 h3 using fun j => hC.orbit (V j) (hV j)
  let 𝓥 := Finset.univ.biUnion 𝓦
  have hV𝓥 : ∀ j, V j ∈ 𝓥 := fun j => Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h1 j⟩
  obtain ⟨K, r, hK, h⟩ := active_word_bounds hG hC hT hP hF hM 𝓥
    (fun W hW => by obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW; exact h2 j W hj)
    (fun μ W hW => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hW
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h3 j μ W hj⟩) k ρ ε hε
  refine ⟨K * (1 + K) ^ k, norms r, by positivity, ?_⟩
  filter_upwards [h] with i hi
  obtain ⟨hp, K', hK', hu⟩ := hi
  constructor
  · intro f hf η hη
    obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (K * (1 + K) ^ k) hη
    obtain ⟨g, hg, hg1, hc⟩ := to_unit (tr := tr) r hf hδ
    have hw := word_unit hV𝓥 hg hg1
    have : ∀ᶠ N in atTop, ∀ s ∈ (word V g).sublists.toFinset, ‖wordVal R z i N s‖ ≤ K :=
      (Finset.eventually_all _).2 fun s hs => hp s (hw.sublist (List.mem_sublists.1 (List.mem_toFinset.1 hs)))
    filter_upwards [this] with N hN
    have := corr_le R z i N V g hK fun s hs => hN s (List.mem_toFinset.2 (List.mem_sublists.2 hs))
    rw [hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)
  · refine ⟨K' * (1 + K') ^ k, by positivity, ?_⟩
    filter_upwards [hu] with N hN f hf
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ, hle⟩ := prod_eps (fun j => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) (f j)) (K' * (1 + K') ^ k) hη
    obtain ⟨g, hg, hg1, hc⟩ := to_unit (tr := tr) r hf hδ
    have hw := word_unit hV𝓥 hg hg1
    have := corr_le R z i N V g hK' fun s hs => hN s (hw.sublist hs)
    rw [hc]
    refine le_trans ?_ hle
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this (Finset.prod_nonneg fun j _ => add_nonneg (apply_nonneg _ _) hδ.le)

theorem massive_bounds {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr} (hG : Grid D)
    (hC : Conventions D) (hT : MassTranslation D) (hP : PairPositive D) (hF : FilledMass D)
    (hM : Price R z D) : FixedPeriodBound R ∧ LimitBound R := by
  have h : ∀ (k : ℕ) (V : Fin k → Label), Both R V := fun k =>
    both_all hC.span fun V hV => massive_generators hG hC hT hP hF hM V hV
  constructor
  · intro k V ρ ε hε
    obtain ⟨_, s, _, h⟩ := h k V ρ ε hε
    exact h.mono fun i hi => let ⟨_, C, _, hC⟩ := hi; ⟨C, s, hC⟩
  · intro k V ρ ε hε
    obtain ⟨A, s, _, h⟩ := h k V ρ ε hε
    refine ⟨A, s, h.mono fun i hi c hc F hF f hf => le_of_forall_pos_le_add fun η hη => ?_⟩
    exact le_of_tendsto (hF f hf).norm (hc.tendsto_atTop.eventually (hi.1 f hf η hη))

#print axioms MassBridge.massive_generators
#print axioms MassBridge.massive_bounds

end MassBridge
end
