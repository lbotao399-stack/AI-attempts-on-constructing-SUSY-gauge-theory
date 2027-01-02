import KernelJets.Mark
import KernelJets.Moving

/-! The exact complex ratio and all its derivatives have the same square-root price at the centre. Each derivative uses at most one quadratic position moment. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {x T P : ℝ} (hx : 0 ≤ x) (small : x ≤ 1)
    (ht : 1 ≤ T) (hd : 0 ≤ D) {f : E → ℂ} (df : ContDiff ℝ K f)
    (bound : ∀ k, 1 ≤ k → k ≤ K → ‖iteratedFDeriv ℝ k f u‖ ≤ D^k * (x^2*T))

include hx small ht hd bound df in
theorem ratio_jet (hp : 0 ≤ P) (h : ‖f u‖ ≤ x^2*P) :
    priced K u (expense K Complex.exp 0 * D*T)
      (x * Real.exp (2*x*P)) (fun w => Complex.exp (f w)-1) := by
  have de := Complex.contDiff_exp.comp df
  refine ⟨de.sub contDiff_const,fun n le => ?_⟩
  by_cases hz : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul]
    exact excess hx small hp h
  have hn : 1 ≤ n := by omega
  rw [no_constant (h := fun w => Complex.exp (f w)) de hn le]
  have he : x^2 ≤ 2*x := by nlinarith
  have hn' := zero_le_one.trans ht
  exact (marked_exp hx small ht hd df bound hn le).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (h.trans (mul_le_mul_of_nonneg_right he hp))) hx)
      (by unfold expense; positivity))

open Filter Topology Metric
variable {Ω : Type} {F : Ω → E → ℂ} {W A : Ω → ℝ}
    (hw : ∀ z, 0 ≤ W z)
    (dv : ∀ z, ContDiff ℝ K (F z))
    (center : ∀ z, ‖F z u‖ ≤ x^2 * A z)
    (b : ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K →
      ‖iteratedFDeriv ℝ k (F z) w‖ ≤ D^k * (x^2 * W z))

include hd hw dv center b in
theorem exponent_near (hk : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 u, ∀ z, ‖F z w‖ ≤ x^2 * (A z + δ*W z) := by
  obtain ⟨r,hr,bd⟩ := Metric.eventually_nhds_iff.mp b
  have zero : (K : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  filter_upwards [ball_mem_nhds u hr,ball_mem_nhds u (show 0 < δ/(1+D) by positivity)]
    with w he h z
  have step := (convex_ball u r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := F z) (C := D*(x^2*W z)) (fun y _ => (dv z).differentiable zero y)
    (fun y hy => by simpa only [norm_iteratedFDeriv_one,pow_one] using bd hy z 1 le_rfl hk)
    (mem_ball_self hr) he
  rw [mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity)] at h
  have a : D*‖w-u‖ ≤ δ := by nlinarith [norm_nonneg (w-u)]
  rw [mul_right_comm D] at step
  have j := step.trans (mul_le_mul_of_nonneg_right a (mul_nonneg (sq_nonneg _) (hw z)))
  exact (norm_le_norm_sub_add _ (F z u)).trans ((add_le_add j (center z)).trans_eq (by ring))

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.ratio_jet
#print axioms XuGap.KernelJets.exponent_near
