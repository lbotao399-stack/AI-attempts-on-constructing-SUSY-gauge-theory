import TargetStressDecay.Rapid
import TargetStressDecay.Split
import TargetStressDecay.High

/-! Sharpness for the scalar inequalities only. Both the unscaled split and the unscaled annular bounds hold at exponent 24. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
theorem critical_split : Split (· ^ (8 : ℕ)) (· ^ (11 : ℕ)) 1 1 := by
  intro E p _ t q _
  rw [one_mul]
  rcases le_total t (E^3) with ht|ht
  · apply le_add_of_nonneg_of_le (by positivity)
    exact (le_div_iff₀ q).mpr ((mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ E^8)).trans_eq (by ring))
  apply le_add_of_le_of_nonneg _ (by positivity)
  have u : Real.sqrt E * Real.sqrt (E^3) = E^2 := by
    rw [← Real.sqrt_mul p.le,show E * E^3 = (E^2)^2 by ring,Real.sqrt_sq (by positivity)]
  calc
    E^8 = E^3 * Real.sqrt E * E^3 * Real.sqrt (E^3) := by
      linear_combination -E^6 * u
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
      (Real.sqrt_le_sqrt ht) (by positivity) (by positivity)

theorem critical_high : Commutator (· ^ (8 : ℕ)) (· ^ (11 : ℕ)) 1 1 1 11 24 := by
  intro E p _ L u
  have r : 0 < L := by linarith
  have b : 1 ≤ ∑' j, shell 11 24 j := by
    have q := (shell_sum (by norm_num : 2*11 < 24)).1
    exact (show 1 ≤ shell 11 24 0 by norm_num [shell]).trans
      (q.le_tsum 0 (fun j _ => by unfold shell; positivity))
  simp only [one_mul]
  rcases le_total 1 (L^4 * E) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      (E/2)^11 ≤ E^11 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ E^11 * (L^4*E) := le_mul_of_one_le_right (by positivity) h
      _ = _ := by field_simp
  apply le_add_of_nonneg_of_le (by positivity)
  have k := pow_le_pow_left₀ (by positivity) h 5
  calc
    (E/2)^11 ≤ E^11 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (L/E)^4 * E^10 / L^24 * (L^4*E)^5 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (k.trans (by rw [one_pow]; exact b)) (by positivity)

theorem critical_little : Tendsto (scaled (· ^ (8 : ℕ)) 5) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun x : ℝ => x^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 0))).pow 3
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  unfold scaled
  field_simp

theorem critical_failure : ¬ Rapid (· ^ (8 : ℕ)) 8 := by
  intro h
  obtain ⟨C,u,v⟩ := small h 4
  have p : 0 < 1 / (1+C) := by positivity
  have q := v _ p (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (show 1 ≤ 1+C by linarith) |>.trans (by norm_num))
  norm_num at q
  field_simp at q
  linarith

end
end TargetStressDecay

#print axioms TargetStressDecay.critical_split
#print axioms TargetStressDecay.critical_high
#print axioms TargetStressDecay.critical_little
#print axioms TargetStressDecay.critical_failure
