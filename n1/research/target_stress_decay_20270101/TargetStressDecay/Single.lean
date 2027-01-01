import TargetStressDecay.Start

/-! The single-value test gives a sixth power throughout the interval below the starting energy, hence supplies the original smallness input. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
theorem local_six {B G : ℝ → ℝ} {A K C e E : ℝ} {m : ℕ}
    (a : 0 ≤ A) (k : 0 ≤ K) (c : 1 ≤ C) (f : 5 ≤ m)
    (pos : ∀ y, 0 < y → 0 ≤ B y) (lo : Low B G A e)
    (hi : ∀ y, 0 < y → y ≤ e → Above B C y m → ∀ L : ℝ, 4 ≤ L →
      scaled G 6 (y/2) ≤ K * (L^4 * (scaled B 5 y)^2 + 1/L^21))
    (p : 0 < E) (q : E ≤ e) (bound : Above B C E m)
    (start : scaled B 5 E ≤ 1 / (threshold A K)^125)
    (mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y)
    {x : ℝ} (r : 0 < x) (s : x ≤ E) : B x ≤ 64/E * x^6 := by
  have d : ∀ n : ℕ, B (E/2^n) ≤ (E/2^n)^5 * (1/(2:ℝ)^n)^1 := by
    intro n
    have h := (bootstrap a k c f pos lo hi p q bound start n).1
    have z := h.trans (one_div_le_one_div_of_le (by positivity) (scale_le _ _ _))
    rw [pow_one,mul_comm]
    exact (div_le_iff₀ (by positivity)).mp z
  exact (interpolate mono p d r s).trans_eq (by ring)

theorem single {B G : ℝ → ℝ} {A K C e E : ℝ} {m : ℕ}
    (a : 0 ≤ A) (k : 0 ≤ K) (c : 1 ≤ C) (f : 5 ≤ m)
    (pos : ∀ y, 0 < y → 0 ≤ B y) (lo : Low B G A e)
    (hi : ∀ y, 0 < y → y ≤ e → Above B C y m → ∀ L : ℝ, 4 ≤ L →
      scaled G 6 (y/2) ≤ K * (L^4 * (scaled B 5 y)^2 + 1/L^21))
    (p : 0 < E) (q : E ≤ e) (bound : Above B C E m)
    (start : scaled B 5 E ≤ 1 / (threshold A K)^125)
    (mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y) :
    Tendsto (scaled B 5) (𝓝[>] 0) (𝓝 0) := by
  have r : Tendsto (fun x : ℝ => 64/E*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul (64/E)
  refine squeeze_zero' ?_ ?_ r
  · filter_upwards [self_mem_nhdsWithin] with x u
    change 0 < x at u
    exact div_nonneg (pos x u) (by positivity)
  have y : ∀ᶠ x : ℝ in 𝓝[>] 0, x < E :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p)
  filter_upwards [y,self_mem_nhdsWithin] with x w u
  change 0 < x at u
  exact (div_le_iff₀ (by positivity : 0 < x^5)).mpr ((local_six a k c f pos lo hi p q bound start mono u w.le).trans_eq (by ring))

end
end TargetStressDecay

#print axioms TargetStressDecay.local_six
#print axioms TargetStressDecay.single
