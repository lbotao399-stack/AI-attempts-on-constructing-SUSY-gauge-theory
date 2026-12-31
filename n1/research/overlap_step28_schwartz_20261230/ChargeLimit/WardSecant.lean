import ChargeLimit.WardShift

/-! Difference quotients of a moving sequence of scalar functions.
Uniformity is only required for the derivative near zero. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}

lemma secant_bound {F D : ℝ → ℂ} (hd : ∀ t, HasDerivAt F (D t) t) (ha : 0 < a)
    {ε : ℝ} (he : ∀ t ∈ Icc 0 a, ‖D t - D 0‖ ≤ ε) :
    ‖(F a - F 0) / (a:ℂ) - D 0‖ ≤ ε := by
  have h (t : ℝ) (_ : t ∈ Icc 0 a) :
      HasDerivWithinAt (fun s => F s - s • D 0) (D t - D 0) (Icc 0 a) t := by
    simpa only [one_smul] using! ((hd t).sub ((hasDerivAt_id' t).smul_const (D 0))).hasDerivWithinAt
  have h' := (convex_Icc 0 a).norm_image_sub_le_of_norm_hasDerivWithin_le h he
    (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le)
  rw [zero_smul,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_pos ha] at h'
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_sub' hn,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,div_le_iff₀ ha]
  simpa [Complex.real_smul,sub_right_comm,mul_comm] using h'

theorem secant_limit {a : ℕ → ℝ} (hp : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 0))
    (F D : ℕ → ℝ → ℂ) (hd : ∀ n t, HasDerivAt (F n) (D n t) t)
    (hu : ∀ ε > 0, ∀ᶠ t in 𝓝 0, ∀ n, ‖D n t - D n 0‖ < ε) :
    Tendsto (fun n => (F n (a n) - F n 0) / (a n:ℂ) - D n 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu (ε/2) (half_pos he))
  filter_upwards [ha.eventually (gt_mem_nhds hr)] with n hn
  rw [dist_zero_right]
  refine (secant_bound (hd n) (hp n) ?_).trans_lt (half_lt_self he)
  intro t ht
  exact (hs (show t ∈ closedBall (0:ℝ) r by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans (le_of_lt hn)) n).le

end ChargeLimit.LatticeWard
