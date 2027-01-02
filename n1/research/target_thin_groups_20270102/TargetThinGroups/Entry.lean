import TargetThinGroups.AllScales

/-! Smallness at the first retained level, with no incoming price or future recurrence at that level. This includes a one-level history. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
theorem thin_le (h : 1 ≤ C) (p : 8 ≤ P) (y₁ : 0 < y) (u : 0 < t) :
    thin C (radius C P) P y t ≤ 1/8 := by
  have a : 0 < P := by linarith
  obtain ⟨r,_,e⟩ := radius_bounds h p
  have v : radius C P * P^C * P ≤ 1 := by
    rw [mul_assoc,← Real.rpow_add_one a.ne']
    apply le_trans _ e.le
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) r.le
  have z := Real.rpow_pos_of_pos a C
  exact (mul_le_of_le_one_right (mul_nonneg r.le z.le) (fall_in y₁ u).2).trans
    (by linarith [mul_le_mul_of_nonneg_left p (mul_nonneg r.le z.le)])

theorem entry (h : 1 ≤ C) (b : 0 ≤ B) (p : 8 ≤ P) (hc : 0 < c)
    (x₁ : 1 ≤ x) (u : 0 < t)
    (eg : g ≤ ordinary C (spectator B C) x + thin C (radius C P) P x t)
    (eh : h₀ l ≤ (spectator B C + radius C P)*screen c x) :
    g + h₀ l ≤ 1/2 := by
  obtain ⟨a,r,_,s⟩ := spectator_bounds b h
  obtain ⟨a',r',_⟩ := radius_bounds h p
  have hq := eh.trans (mul_le_of_le_one_right (add_nonneg a.le a'.le) (screen_le hc x₁))
  have y := ordinary_le x₁ (zero_le_one.trans h) a.le
  have z := thin_le h p (zero_lt_one.trans_le x₁) u
  have f := show C * spectator B C ≤ 1/8 from by
    have c0 := zero_le_one.trans h
    unfold spectator
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg b (zero_le_one.trans h)]
  linarith

end
end TargetThinGroups

#print axioms TargetThinGroups.thin_le
#print axioms TargetThinGroups.entry
