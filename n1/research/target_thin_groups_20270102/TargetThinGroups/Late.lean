import TargetThinGroups.Multiple

/-! Select the large-scale conditions ahead of the thin scale, the price sequence and the terminal cutoff. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def late (L D c J B x : ℝ) : Prop :=
  1 ≤ x ∧
  (∀ p, 0 ≤ p → p ≤ B * x ^ ((1:ℝ)/40) → ∀ n : ℕ,
    load L D c x n * reserve J p ≤ screen c x) ∧
  (∀ p, p ≤ B * x ^ ((1:ℝ)/40) → ∀ y, x ≤ y → p * screen c y ≤ 1) ∧
  (∀ y, 1 ≤ y → y ≤ x → ∀ n : ℕ,
    y ^ (D * ((n : ℝ) + 2)) ≤ Real.exp (c / 2 * (n + 1) * stretch x)) ∧
  x^4 * screen c x ≤ x⁻¹

theorem eventually_late {D J : ℝ} (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c)
    (hj : 0 ≤ J) (B : ℝ) : ∀ᶠ x in atTop, late L D c J B x := by
  filter_upwards [eventually_ge_atTop (1:ℝ), start (B := B) hl hc hd hj,
    screen_pay hc B, cross_scale hd hc, scalar_decay hc] with x hx a b d e
  exact ⟨hx,a,b,d,e⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.late
#print axioms TargetThinGroups.eventually_late
