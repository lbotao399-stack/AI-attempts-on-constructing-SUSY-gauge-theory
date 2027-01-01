import ChargeLimit.ForestResidual

/-! End the walk at a tree edge or a two-link crossing, whichever is reached first. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

theorem Length.residual_le (h : Length L) (hf : Fixed U) (x : Lattice N) (i : Fin 4) (b : Bit) :
    residual L U x b i ≤ travel L U x i b := by
  by_cases hb : b = root
  · rw [hb,h.branch hf x (show Branch root i from fun _ _ => rfl)]
    exact travel_nonneg _ _ _ _ _
  rcases lt_trichotomy i (top b hb) with hij|he|hij
  · have hs := h.higher hf x (top_branch hb) hij
    rw [hi_lo (top_on hb)] at hs
    exact hs.trans ((add_le_add (h.residual_le hf x i (lo b (top b hb))) le_rfl).trans_eq
      (extend L U x i (top_on hb)))
  · rw [he]
    have hs := h.frontier hf x (top_branch hb)
    rwa [hi_lo (top_on hb),h.skip] at hs
  have hk : Branch b i := by
    intro k hk
    exact Bool.eq_false_iff.mpr fun ho => (below hb ho).not_gt (hij.trans_le hk)
  rw [h.branch hf x hk]
  exact travel_nonneg _ _ _ _ _
termination_by (active b).card
decreasing_by exact smaller hb

lemma Length.active_bound (h : Length L) (hf : Fixed U) (x : Lattice N) (i : Fin 4) (b : Bit) :
    residual L U x b i ^ 2 ≤
      ((active (lo b i)).card:ℝ) * ∑ j ∈ active (lo b i), 2 * cell L U x i j := by
  have hr := h.residual_le hf x i b
  rw [← h.skip U x b i] at hr
  have he : travel L U x i (lo b i) ^ 2 ≤
      ((active (lo b i)).card:ℝ) * ∑ j ∈ active (lo b i), price L U x i j ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [price_sq] at he
  exact (pow_le_pow_left₀ (h.nonneg _) hr 2).trans he

end ChargeLimit.Forest
