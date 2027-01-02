import TargetThinGroups.Balance

/-! A per-root bound before estimating either the remaining finite levels or the scalar sum. The active multiplicities and upper cutoff may depend on the root and on the finite partial sum. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology Finset
variable {L D c J B C P F b₀ b₁ b₂ : ℝ} {l q : ℕ} {M x₀ : ℕ → ℝ}
def cap (b₀ b₁ b₂ : ℝ) := b₀ + b₁ * (1/2) + b₂ * (3/4)

def account (L D c J B C P b₀ b₁ b₂ : ℝ) (M : ℕ → ℝ) (l q : ℕ) (u : ℝ) : Prop :=
  ∃ (n : ℕ) (p g h Y : ℕ → ℝ) (S : ℕ → Finset ℕ), l ≤ n ∧
    inputs L D c J B C (spectator B C) (radius C P) P M p g h q l n ∧
    g l ≤ ordinary C (spectator B C) (M l) + thin C (radius C P) P (M l) (M q) ∧
    (∀ i ∈ Ico l n, 1 ≤ Y i ∧ Y i ≤ M i) ∧
    u ≤ b₀ + b₁ * (g l + h l) + b₂ * drift L D c J M Y p g h l n S

theorem pay_account (a : ∀ i ≥ l, prepared L D c J B (M i))
    (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c) (hj : 0 ≤ J) (hb : 0 ≤ B) (hC : 1 ≤ C)
    (t : ∀ i ≥ l, 3 * M i ≤ M (i+1)) (hq : l ≤ q) (p8 : 8 ≤ P)
    (f : 0 ≤ b₁) (r : 0 ≤ b₂) {u : ℝ}
    (w : account L D c J B C P b₀ b₁ b₂ M l q u) :
    u ≤ cap b₀ b₁ b₂ := by
  obtain ⟨n,p,g,h,Y,S,e,d,s,m,v⟩ := w
  obtain ⟨z,b,_⟩ := balance a hl hd hc hj hb hC t hq p8 e d s Y m S
  exact v.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left z f))
    (mul_le_mul_of_nonneg_left b r))

end
end TargetThinGroups

#print axioms TargetThinGroups.cap
#print axioms TargetThinGroups.account
#print axioms TargetThinGroups.pay_account
