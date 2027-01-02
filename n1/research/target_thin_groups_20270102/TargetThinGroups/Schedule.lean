import TargetThinGroups.Radii

/-! One starting index works for all later thin scales, cutoff depths, prices and histories. The radius on ordinary labels is fixed before those choices. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
theorem schedule (hx : Tendsto X atTop atTop)
    (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c) (hj : 0 ≤ J) (hB : 0 ≤ B) (hC : 1 ≤ C) :
    ∃ l : ℕ, (∀ i ≥ l, late L D c J B (X i)) ∧
      ∀ q ≥ l, ∀ P : ℝ, 8 ≤ P → ∀ n : ℕ, ∀ p₀ g₀ h₀ : ℕ → ℝ,
      inputs L D c J B C (spectator B C) (radius C P) P X p₀ g₀ h₀ q l n →
      (∀ i, l ≤ i → i ≤ n →
        h₀ i ≤ (spectator B C + radius C P)*screen c (X i)) ∧
      ∀ i, l ≤ i → i < n → p₀ i * (g₀ (i+1) + h₀ (i+1)) ≤ 1/2 := by
  obtain ⟨l,a⟩ := eventually_atTop.1 (hx.eventually (eventually_late hl hd hc hj B))
  refine ⟨l,a,?_⟩
  intro q hq P hp n p₁ g₁ h₁ data
  obtain ⟨v,t,e,f⟩ := spectator_bounds hB hC
  obtain ⟨r,u,b⟩ := radius_bounds hC hp
  exact run a hl hc hj hB hC (zero_lt_one.trans_le (a q hq).1) hp r.le v.le
    (by linarith) b.le e f data

end
end TargetThinGroups

#print axioms TargetThinGroups.schedule
