import TargetThinGroups.Account

/-! Variable one-step ratios and variable inherited constants can be priced with half the cover rate. No uniform bound on those ratios is required. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
variable {L₀ J₀ : ℕ → ℝ}
def eligible (D c K x : ℝ) : Prop :=
  1 ≤ x ∧ x ^ K ≤ Real.exp (c / 2 * stretch x) ∧
  ∀ y, 1 ≤ y → y ≤ x → ∀ n : ℕ,
    y ^ (D * ((n : ℝ) + 2)) ≤ Real.exp (c / 2 * (n+1) * stretch x)

theorem eligible_late (hd : 0 ≤ D) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ x in atTop, eligible D c K x := by
  filter_upwards [eventually_ge_atTop (1:ℝ), dominates (half_pos hc) 1 K, cross_scale hd hc]
    with x e h s
  rw [one_mul] at h
  exact ⟨e,h,s⟩

theorem absorb (b : eligible D c K x) (hc : 0 < c) (hl : 1 ≤ L) (hr : L ≤ x)
    (n : ℕ) : load L D c x n * Real.exp (c/2 * stretch x) ≤ load 1 D (c/2) x n := by
  unfold load
  rw [Real.one_rpow,one_mul]
  have a := b.2.2 L hl hr n
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hx := zero_le_one.trans (stretch_one b.1)
  linarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)) hx]

end
end TargetThinGroups

#print axioms TargetThinGroups.eligible
#print axioms TargetThinGroups.eligible_late
#print axioms TargetThinGroups.absorb
