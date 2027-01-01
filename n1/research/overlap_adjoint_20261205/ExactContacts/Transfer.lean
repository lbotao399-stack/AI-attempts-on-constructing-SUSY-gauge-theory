import ExactContacts.Annulus

/-!
# Transfer a volume lower bound to a fixed real parameter interval
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

theorem outer_control {a B : ℝ} (ha : 0 < a) (hb : 0 < B) :
    ∃ k : ℕ, B * ((3:ℝ)/6)^k < a := by
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one (div_pos ha hb) (show (3:ℝ)/6 < 1 by norm_num)
  exact ⟨k,(lt_div_iff₀' hb).mp h⟩

theorem transfer {a B : ℝ} (ha : 0 < a) (hb : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : ℕ}, 0 < V → ∀ F : ℂ → ℂ,
      (∀ z, ‖z‖ < 2 → DifferentiableAt ℂ F z) →
      (∀ z, ‖z‖ < 2 → ‖F z‖ ≤ B^V) → a^V ≤ ‖F 0‖ →
      ∃ t ∈ Icc (1/4:ℝ) 1, c^V ≤ ‖F t‖ := by
  obtain ⟨k,hk⟩ := outer_control ha hb
  refine ⟨a / 3^k, by positivity, ?_⟩
  intro V v F d b l
  let G := fun w : ℂ => F (parameter w) * (3/w)^(k*V)
  have e : (3:ℂ) ∈ ringSet := by norm_num [ringSet]
  have h : DifferentiableOn ℂ G (closure ringSet) := by
    rw [ring_closed.closure_eq]
    intro w hw
    have p : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw.1)
    have i : DifferentiableAt ℂ parameter w := by
      unfold parameter
      fun_prop (disch := assumption)
    exact ((DifferentiableAt.comp w (d _ (parameter_bound hw)) i).mul
      (((differentiableAt_const _).div differentiableAt_id p).pow _)).differentiableWithinAt
  obtain ⟨w,u,m⟩ := Complex.exists_mem_frontier_isMaxOn_norm ring_bounded ⟨_,e⟩ h.diffContOnCl
  have h3 : ‖G 3‖ ≤ ‖G w‖ := m (subset_closure e)
  simp only [G,parameter_zero,div_self (by norm_num : (3:ℂ) ≠ 0),one_pow,mul_one,
    norm_mul,norm_pow,norm_div,Complex.norm_ofNat] at h3
  rcases ring_frontier u with q|q
  · obtain ⟨t,r,s⟩ := parameter_range q
    rw [s,q,div_one,pow_mul] at h3
    refine ⟨t,r,?_⟩
    rw [div_pow]
    exact (div_le_iff₀ (by positivity)).mpr (l.trans h3)
  have g := b _ (parameter_bound (w:=w) (ring_closed.closure_eq ▸ frontier_subset_closure u))
  rw [q,pow_mul] at h3
  have f := pow_lt_pow_left₀ hk (by positivity) v.ne'
  rw [mul_pow] at f
  exact False.elim (not_le_of_gt f ((l.trans h3).trans
    (mul_le_mul_of_nonneg_right g (by positivity))))

end ExactContacts.Radial
