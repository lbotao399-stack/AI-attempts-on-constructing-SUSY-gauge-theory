import TargetThinGroups.Drift

/-! The actual accumulated scalar bound is independent of the number of retained scales and of the finite multiplicity cutoffs. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
theorem drift_bound (a : ∀ i ≥ l, prepared L D c J B (X i))
    (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c) (hj : 0 ≤ J) (hb : 0 ≤ B) (hC : 1 ≤ C)
    (g : ∀ i ≥ l, 3 * X i ≤ X (i+1)) (hq : l ≤ q) (p8 : 8 ≤ P) (e : l ≤ n)
    (data : inputs L D c J B C (spectator B C) (radius C P) P X p₀ g₀ h₀ q l n)
    (Y : ℕ → ℝ) (m : ∀ i ∈ Ico l n, 1 ≤ Y i ∧ Y i ≤ X i) (S : ℕ → Finset ℕ) :
    drift L D c J X Y p₀ g₀ h₀ l n S ≤
      (spectator B C + radius C P) * (3 * (X l)⁻¹) := by
  obtain ⟨v,t,f,s⟩ := spectator_bounds hb hC
  obtain ⟨r,u,b⟩ := radius_bounds hC p8
  have d := add_nonneg v.le r.le
  have ht := zero_lt_one.trans_le (a q hq).1.1
  obtain ⟨j,_⟩ := run (fun i hi => (a i hi).1) hl hc hj hb hC ht p8 r.le v.le
    (by linarith) b.le f s data
  have pr : ∀ i ∈ Ico l n, 0 ≤ p₀ i ∧ p₀ i ≤ B * X i ^ ((1:ℝ)/40) := by
    intro i hi
    obtain ⟨il,ni⟩ := mem_Ico.mp hi
    exact ⟨(data.2 i il ni).2.1,(data.2 i il ni).2.2.1⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (scales_sum a hl hd hj g e pr Y m S) d)
  unfold drift
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨il,ni⟩ := mem_Ico.mp hi
  obtain ⟨xy,pn,ps,pt,gn,ge,hn,_⟩ := data.2 i il ni
  have tg := (one_group (a i il).1.1 xy ht hb p8 hC r.le v.le
    b.le f s pn ps pt gn ge).2
  have l' := Nat.le_succ_of_le il
  have hp := (j (i+1) l' ni).trans (mul_le_of_le_one_right d
    (screen_le hc (a (i+1) l').1.1))
  rw [mul_sum]
  exact sum_le_sum fun k _ => increment_le hl hj pn (m i hi).1 (by linarith) d hn hp tg k

end
end TargetThinGroups

#print axioms TargetThinGroups.drift_bound
