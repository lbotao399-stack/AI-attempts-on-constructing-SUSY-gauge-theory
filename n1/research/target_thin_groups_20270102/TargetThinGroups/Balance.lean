import TargetThinGroups.DriftBound

/-! A uniform budget on the fixed level and the full later scalar sum. The same starting index also validates every use of the guard. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
theorem balance (a : ∀ i ≥ l, prepared L D c J B (X i))
    (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c) (hj : 0 ≤ J) (hb : 0 ≤ B) (hC : 1 ≤ C)
    (g : ∀ i ≥ l, 3 * X i ≤ X (i+1)) (hq : l ≤ q) (p8 : 8 ≤ P) (e : l ≤ n)
    (data : inputs L D c J B C (spectator B C) (radius C P) P X p₀ g₀ h₀ q l n)
    (single : g₀ l ≤ ordinary C (spectator B C) (X l) +
      thin C (radius C P) P (X l) (X q))
    (Y : ℕ → ℝ) (m : ∀ i ∈ Ico l n, 1 ≤ Y i ∧ Y i ≤ X i) (S : ℕ → Finset ℕ) :
    g₀ l + h₀ l ≤ 1/2 ∧ drift L D c J X Y p₀ g₀ h₀ l n S ≤ 3/4 ∧
    ∀ i, l ≤ i → i < n → p₀ i * (g₀ (i+1) + h₀ (i+1)) ≤ 1/2 := by
  obtain ⟨v,t,f,s⟩ := spectator_bounds hb hC
  obtain ⟨r,u,b⟩ := radius_bounds hC p8
  have ht := zero_lt_one.trans_le (a q hq).1.1
  obtain ⟨j,z⟩ := run (fun i hi => (a i hi).1) hl hc hj hb hC ht p8 r.le v.le
    (by linarith) b.le f s data
  have xl := (a l le_rfl).1.1
  refine ⟨entry hC hb p8 hc xl ht single (j l le_rfl e),?_,z⟩
  apply (drift_bound a hl hd hc hj hb hC g hq p8 e data Y m S).trans
  have w : (X l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ xl
  linarith [mul_le_mul_of_nonneg_left w (add_nonneg v.le r.le)]

end
end TargetThinGroups

#print axioms TargetThinGroups.balance
