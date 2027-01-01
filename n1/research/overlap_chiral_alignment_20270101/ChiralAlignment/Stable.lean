import ChiralAlignment.Condition

/-! The same prefix in both measurements. The odd factor may vanish in the unobserved suffix. No reciprocal of a suffix factor occurs. -/

noncomputable section

open Filter Topology Set Function
open Complex ChargedWave
namespace ChiralAlignment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {s : ℕ → Step} {q N : ℕ} {w C : ℝ}

theorem gain (h : Drift s q w C) :
    0 < tail s 0 q ∧ max 1 |(tail s 0 q)⁻¹| ≤ Real.exp C := by
  have t : tail s 0 q = weight s q Step.odd / weight s q Step.even := by
    have k : Finset.Ico 0 q = Finset.range q := by ext; simp
    rw [tail,Finset.prod_div_distrib,k]
    rfl
  have e : 0 < weight s q Step.even := by rw [← exp_cost h.ep]; exact Real.exp_pos _
  have b : Real.exp (-C) ≤ tail s 0 q := by rw [t,le_div_iff₀ e]; exact odd_floor h
  have p := lt_of_lt_of_le (Real.exp_pos _) b
  have n : 0 ≤ C := (abs_nonneg _).trans h.even
  refine ⟨p,max_le (Real.one_le_exp_iff.mpr n) ?_⟩
  rw [abs_of_pos (inv_pos.mpr p)]
  simpa only [one_div,Real.exp_neg,inv_inv] using one_div_le_one_div_of_le (Real.exp_pos _) b

theorem stable (h : Drift s q w C) (a b : V × V) :
    ‖a-b‖ ≤ Real.exp C * ‖total s q a - total s q b‖ := by
  have g := gain h
  have t := norm_turn (tail s 0 q)⁻¹ (turn (tail s 0 q) (a-b))
  rw [turn_mul,inv_mul_cancel₀ g.1.ne',turn_one,turn_sub] at t
  exact t.trans (mul_le_mul_of_nonneg_right g.2 (norm_nonneg _))

theorem compare_full (h : Drift s q w C) (r : q ≤ N)
    (u : even s q N ≠ 0) (a v : V × V) :
    ‖a - intrinsic s q N v.1 v.2‖ ≤ Real.exp C * ‖total s q a - total s N v‖ := by
  rw [channel s q N u v,← finite_split s r v]
  exact stable h _ _

end ChiralAlignment

#print axioms ChiralAlignment.gain
#print axioms ChiralAlignment.stable
#print axioms ChiralAlignment.compare_full
