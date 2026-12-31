import ScalarCentering.Wave

namespace ScalarCentering

variable {X : Box} {t j : ℕ}

noncomputable def sample (X : Box) (t : ℕ) (f : Point → ℝ) :=
  gridSum (X.n t) (X.a t) f 0

theorem sample_total (X : Box) (t : ℕ) (f : Point → ℝ) :
    sample X t f = fineTotal (X.n t) (X.a t) f := by
  simp only [sample, gridSum, zero_add, fineTotal]

theorem surviving_mode (X : Box) (htj : t ≤ j) :
    sample X t (wave (X.a j)) = X.side ^ 4 := by
  rw [sample_total, fineTotal]
  simp only [wave_sample X htj, Finset.sum_const, Finset.card_univ, grid_card, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_pow, mul_one]
  rw [side_at X t]
  ring

theorem canceled_mode (hL : 3 ∣ X.L) (hjt : j < t) :
    sample X t (wave (X.a j)) = 0 := by
  let F := gridSum (X.n t) (X.a t) (wave (X.a j))
  have h0 := wave_box X j
  rw [side_at X t] at h0
  have hp : OnTorus (X.a j / 3) F := by
    obtain ⟨k, hk⟩ := third_spacing hL hjt
    rw [hk]
    exact period_multiple (grid_period h0) k
  have hp' := torus_line hp 0 0
  have hr : F (step 0 (X.a j / 3)) = F 0 := by simpa [step] using hp' 0
  have hl : F (step 0 (-(X.a j / 3))) = F 0 := by simpa [step] using hp'.neg 0
  have hsum : F (step 0 (X.a j / 3)) + F (step 0 (-(X.a j / 3))) = -F 0 := by
    unfold F gridSum
    rw [← smul_add, ← Finset.sum_add_distrib, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [add_comm (step _ _), add_comm (step _ _), zero_add]
    exact third_turn (spacing X j).1 _
  rw [hr, hl] at hsum
  change F 0 = 0
  linarith

theorem select_mode (hL : 3 ∣ X.L) (t j : ℕ) :
    sample X t (wave (X.a j)) - sample X (t+1) (wave (X.a j)) =
      if j = t then X.side ^ 4 else 0 := by
  rcases lt_trichotomy j t with h | h | h
  · rw [canceled_mode hL h, canceled_mode hL (by omega : j < t+1), if_neg h.ne, sub_zero]
  · subst j
    rw [surviving_mode X le_rfl, canceled_mode hL (Nat.lt_succ_self t), if_pos rfl, sub_zero]
  · rw [surviving_mode X h.le, surviving_mode X h, if_neg h.ne', sub_self]

end ScalarCentering

#print axioms ScalarCentering.sample_total
#print axioms ScalarCentering.surviving_mode
#print axioms ScalarCentering.canceled_mode
#print axioms ScalarCentering.select_mode
