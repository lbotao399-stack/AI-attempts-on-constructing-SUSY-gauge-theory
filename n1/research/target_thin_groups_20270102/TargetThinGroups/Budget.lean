import TargetThinGroups.Thin

/-! Check the hypothesis of (20) before invoking it. Squaring the two one-group pieces consumes one copy of each radius. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
theorem one_group {t p B ρ P g : ℝ}
    (hx : 1 ≤ x) (h : x ≤ y) (ht : 0 < t)
    (b : 0 ≤ B) (hP : 8 ≤ P) (hC : 1 ≤ C) (hr : 0 ≤ ρ) (v : 0 ≤ r)
    (budget : ρ * P ^ (2*C+1) ≤ 1)
    (small : B*C*r ≤ 1/8) (square : 2*(C*r)^2 ≤ r)
    (u : 0 ≤ p) (ps : p ≤ B * x ^ ((1:ℝ)/40)) (pu : p ≤ P * rise x t)
    (hg : 0 ≤ g) (ge : g ≤ ordinary C r y + thin C ρ P y t) :
    p * g ≤ 1/4 ∧ g^2 ≤ r + ρ := by
  obtain ⟨a,d⟩ := thin_bounds (zero_lt_one.trans_le hx) h ht hP hC hr budget pu
  have co := zero_le_one.trans hC
  constructor
  · have e := ordinary_pay hx h b co v ps
    linarith [mul_le_mul_of_nonneg_left ge u]
  · have z := hx.trans h
    have hy := zero_le_one.trans z
    have o : 0 ≤ ordinary C r y := by unfold ordinary; positivity
    have s := pow_le_pow_left₀ o (ordinary_le z co v) 2
    have eg := pow_le_pow_left₀ hg ge 2
    nlinarith [sq_nonneg (ordinary C r y - thin C ρ P y t)]

end
end TargetThinGroups

#print axioms TargetThinGroups.one_group
