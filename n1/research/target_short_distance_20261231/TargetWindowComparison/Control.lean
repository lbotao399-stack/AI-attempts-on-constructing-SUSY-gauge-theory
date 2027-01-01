import TargetWindowComparison.Zoom

/-! Off-diagonal uniform control on one compact product gives all narrow windows. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

variable {m : ℕ} {z : Fin m → Space} {K L : (Fin m → Space) → ℂ}

theorem sample_sub_le (p : ℕ) (h : Near z K) (g : Near z L) {ε : ℝ}
    (b : ∀ x ∈ Metric.closedBall z (1/4), ‖K x - L x‖ ≤ ε) :
    ‖sample p z K - sample p z L‖ ≤ ε := by
  rw [sample,sample,← integral_sub (h.integrable p) (g.integrable p)]
  have hi := (density_integrable p z).mul_const ε
  have ht : ∫ x, density p z x * ε = ε := by rw [integral_mul_const,mass,one_mul]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans ht.le
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (positive p z x)]
  by_cases hn : density p z x = 0
  · simp only [hn,zero_mul,le_refl]
  exact mul_le_mul_of_nonneg_left (b x ((density_support p z hn).trans (width_le p)))
    (positive p z x)

theorem tested_limit {ι : Type} {l : Filter ι} (p : ℕ) {Y : ι → (Fin m → Space) → ℂ}
    (h : ∀ n, Near z (Y n)) (g : Near z K)
    (e : TendstoUniformlyOn Y K l (Metric.closedBall z (1/4))) :
    Tendsto (fun n => sample p z (Y n)) l (𝓝 (sample p z K)) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e _ (half_pos hp)] with n hn
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (sample_sub_le p (h n) g ?_) (half_lt_self hp)
  intro x hx
  rw [← dist_eq_norm,dist_comm]
  exact (hn x hx).le

end
end TargetReconstruction.ShortTest
