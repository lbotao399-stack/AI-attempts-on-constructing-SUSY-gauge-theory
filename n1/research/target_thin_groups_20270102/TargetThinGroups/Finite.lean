import TargetThinGroups.Backward

/-! Raw one-group estimates and the conditional multi-group inequality along a finite history. The price and the array bounds always refer to the same step. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
def inputs (L D c J B C r ρ P : ℝ) (X p₀ g₀ h₀ : ℕ → ℝ) (q l n : ℕ) : Prop :=
  h₀ n = 0 ∧
  ∀ i, l ≤ i → i < n →
    X i ≤ X (i+1) ∧ 0 ≤ p₀ i ∧
    p₀ i ≤ B * X i ^ ((1:ℝ)/40) ∧ p₀ i ≤ P * rise (X i) (X q) ∧
    0 ≤ g₀ (i+1) ∧
    g₀ (i+1) ≤ ordinary C r (X (i+1)) + thin C ρ P (X (i+1)) (X q) ∧
    0 ≤ h₀ (i+1) ∧
    step L D c J (X i) (p₀ i) (g₀ (i+1)) (h₀ (i+1)) (h₀ i)

theorem run (a : ∀ i ≥ l, late L D c J B (X i))
    (hl : 1 ≤ L) (hc : 0 < c) (hj : 0 ≤ J) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (ht : 0 < X q) (hP : 8 ≤ P) (hr : 0 ≤ ρ) (u : 0 ≤ r) (sm : r + ρ ≤ 1/4)
    (budget : ρ * P ^ (2*C+1) ≤ 1) (small : B*C*r ≤ 1/8) (sq : 2*(C*r)^2 ≤ r)
    (data : inputs L D c J B C r ρ P X p₀ g₀ h₀ q l n) :
    (∀ s, l ≤ s → s ≤ n → h₀ s ≤ (r+ρ)*screen c (X s)) ∧
    ∀ s, l ≤ s → s < n → p₀ s * (g₀ (s+1) + h₀ (s+1)) ≤ 1/2 := by
  have reduce : ∀ i, l ≤ i → i < n → h₀ (i+1) ≤ (r+ρ)*screen c (X (i+1)) →
      p₀ i * (g₀ (i+1) + h₀ (i+1)) ≤ 1/2 ∧ h₀ i ≤ (r+ρ)*screen c (X i) := by
    intro i il ni prev
    obtain ⟨xy,pn,ps,pt,gn,ge,hn,rec⟩ := data.2 i il ni
    exact backward (a i il) hl hc hj hB hC xy ht hP hr u sm budget small sq
      pn ps pt gn ge hn prev rec
  have e : ∀ i, l ≤ i → i ≤ n → h₀ i ≤ (r+ρ)*screen c (X i) := by
    intro i il ni
    refine Nat.decreasingInduction' (P := fun j => h₀ j ≤ (r+ρ)*screen c (X j))
      (fun j jn ij prev => (reduce j (il.trans ij) jn prev).2) ni ?_
    rw [data.1]
    exact mul_nonneg (add_nonneg u hr) screen_pos.le
  exact ⟨e,fun i il ni => (reduce i il ni (e (i+1) (Nat.le_succ_of_le il) ni)).1⟩

end
end TargetThinGroups

#print axioms TargetThinGroups.inputs
#print axioms TargetThinGroups.run
