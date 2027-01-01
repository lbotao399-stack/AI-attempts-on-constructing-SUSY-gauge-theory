import TargetStressDecay.Rates

/-! Remove a large heat frequency at one fixed multiple of 1/r, then let that multiple grow. This argument has no rate assumption on the input little-o. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
theorem short_of_limit {B : ℝ → ℝ} {k : ℕ}
    (mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y)
    (lim : Tendsto (scaled B k) (𝓝[>] 0) (𝓝 0)) : Short B k := by
  obtain ⟨s,p,u⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (lim (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  change 0 < s at p
  let C := max 1 (B 1/s^k)
  have c : 1 ≤ C := le_max_left _ _
  refine ⟨C,zero_le_one.trans c,fun E v w => ?_⟩
  rcases le_total E s with b|b
  · have h : B E / E^k < 1 := u (show E ∈ Set.Ioc 0 s from ⟨v,b⟩)
    exact (div_le_iff₀ (by positivity)).mp (h.le.trans c)
  have y : B 1 ≤ C*s^k := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  exact (mono _ _ v w).trans (y.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ p.le b k) (zero_le_one.trans c)))

theorem ratio_error {B D : ℝ → ℝ} {k : ℕ} {C r L : ℝ}
    (cost : ∀ t, 1 ≤ t → D t ≤ C/t^k)
    (err : ∀ t E, 0 < t → 0 < E → D t ≤ B E + 2*Real.exp (-(t/2*E))*D (t/2))
    (p : 2 ≤ r) (q : 0 < L) :
    D r * r^k ≤ scaled B k (2*L/r) * (2*L)^k + 2*Real.exp (-L)*C*2^k := by
  have t : 0 < r := by linarith
  have z := err r (2*L/r) t (by positivity)
  rw [show r/2*(2*L/r) = L by field_simp] at z
  apply (mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ r^k)).trans
  rw [add_mul]
  apply add_le_add
  · exact le_of_eq (by unfold scaled; rw [div_pow]; field_simp)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cost _ (show 1 ≤ r/2 by linarith)) (by positivity : 0 ≤ 2*Real.exp (-L)))
    (by positivity : 0 ≤ r^k)).trans_eq (by rw [div_pow];field_simp)

theorem ratio_limit {B D : ℝ → ℝ} {k : ℕ}
    (nonneg : ∀ r, 0 < r → 0 ≤ D r) (long : Long D k)
    (err : ∀ t E, 0 < t → 0 < E → D t ≤ B E + 2*Real.exp (-(t/2*E))*D (t/2))
    (lim : Tendsto (scaled B k) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => D r * r^k) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := long
  rw [Metric.tendsto_nhds]
  intro ε p
  have t : Tendsto (fun L => 2*Real.exp (-L)*C*2^k) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (2:ℝ)).mul_const C).mul_const (2^k)
  have s : 0 < ε/2 := by positivity
  obtain ⟨L,q,a⟩ := ((eventually_gt_atTop 0).and (t.eventually (gt_mem_nhds s))).exists
  have y : Tendsto (fun r : ℝ => 2*L/r) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,?_⟩
    filter_upwards [eventually_gt_atTop 0] with r v
    exact show 0 < 2*L/r by positivity
  have w : Tendsto (fun r => scaled B k (2*L/r) * (2*L)^k) atTop (𝓝 0) := by
    simpa using (lim.comp y).mul_const ((2*L)^k)
  filter_upwards [eventually_ge_atTop 2,w.eventually (gt_mem_nhds s)] with r u b
  have z : 0 < r := by linarith
  rw [dist_zero_right,Real.norm_of_nonneg (mul_nonneg (nonneg _ z) (by positivity))]
  exact (ratio_error h err u q).trans_lt ((add_lt_add b a).trans_eq (add_halves ε))

end
end TargetStressDecay

#print axioms TargetStressDecay.short_of_limit
#print axioms TargetStressDecay.ratio_error
#print axioms TargetStressDecay.ratio_limit
