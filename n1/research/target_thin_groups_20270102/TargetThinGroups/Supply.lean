import TargetThinGroups.Index

/-! Check a history using the single price inequality in Short (1). Both cross-scale bounds and the polynomial constraint on the varying inherited constant are outputs. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
def raw (X M L₀ J₀ p₀ g₀ h₀ : ℕ → ℝ) (D c C r ρ : ℝ) (q l n : ℕ) : Prop :=
  h₀ n = 0 ∧ ∀ i, l ≤ i → i < n →
    J₀ i ≤ L₀ i ^ ((1:ℝ)/600) * L₀ i ∧ M i ≤ M (i+1) ∧
    0 ≤ p₀ i ∧ p₀ i ≤ slow 1 (X i) ∧
    0 ≤ g₀ (i+1) ∧
    g₀ (i+1) ≤ ordinary C r (M (i+1)) +
      thin C ρ (slow 1 (X q)) (M (i+1)) (M q) ∧
    0 ≤ h₀ (i+1) ∧
    step (L₀ i) D c (J₀ i) (M i) (p₀ i) (g₀ (i+1)) (h₀ (i+1)) (h₀ i)

theorem supply {r ρ : ℝ} (h : controls X M l)
    (d : ∀ i ≥ l, 1 ≤ L₀ i ∧ L₀ i ≤ M i) (s : l ≤ q)
    (v : raw X M L₀ J₀ p₀ g₀ h₀ D c C r ρ q l n) :
    varying L₀ J₀ D c 2 1 C r ρ (slow 1 (X q)) M p₀ g₀ h₀ q l n := by
  refine ⟨v.1,?_⟩
  intro i il ni
  obtain ⟨m,w⟩ := d i il
  obtain ⟨b,t,p,r₁,u,y,f,j⟩ := v.2 i il ni
  rw [one_mul]
  exact ⟨m,w,ratio_order m w b,t,p,r₁.trans (h.1 i il).2,r₁.trans (h.2 q s i il),u,y,f,j⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.raw
#print axioms TargetThinGroups.supply
