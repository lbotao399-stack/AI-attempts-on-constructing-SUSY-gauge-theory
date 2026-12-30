import LoScalarClaim

/-!
# A twice continuously differentiable local minimum is quadratically bounded
-/
noncomputable section
open MeasureTheory Filter Topology Set Asymptotics
open scoped ContDiff
namespace LorentzScalar

theorem subinterval {s t : ℝ} (h : t ∈ uIcc 0 s) : |t| ≤ |s| := by
  rcases mem_uIcc.mp h with i|i
  · rw [abs_of_nonneg i.1]
    exact i.2.trans (le_abs_self s)
  · rw [abs_of_nonpos i.2]
    exact (neg_le_neg i.1).trans (neg_le_abs _)

theorem minimum {g : ℝ → ℝ} (h : ContDiffAt ℝ 2 g 0) (z : g 0 = 0)
    (k : ∀ᶠ s in 𝓝 0, 0 ≤ g s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in 𝓝 0, g s ≤ (C * |s|)^2 := by
  have a : IsLocalMin g 0 := by
    change ∀ᶠ x in 𝓝 0, g 0 ≤ g x
    rwa [z]
  have d : ContDiffAt ℝ 1 (deriv g) 0 := by
    exact (h.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  obtain ⟨C,p,l⟩ := (d.differentiableAt le_rfl).isBigO_sub.exists_pos
  obtain ⟨δ,q,b⟩ := Metric.eventually_nhds_iff.mp ((h.eventually (by norm_num)).and l.bound)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr p,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) q] with s hs
  have j (t : ℝ) (i : t ∈ uIcc 0 s) : dist t 0 < δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hs
    rw [Real.dist_eq,sub_zero]
    exact (subinterval i).trans_lt hs
  have v (t : ℝ) (i : t ∈ uIcc 0 s) : ‖deriv g t‖ ≤ C * |s| := by
    have e := (b (j t i)).2
    rw [a.deriv_eq_zero,sub_zero,sub_zero,Real.norm_eq_abs t] at e
    exact e.trans (mul_le_mul_of_nonneg_left (subinterval i) p.le)
  have e := (convex_uIcc (𝕜 := ℝ) 0 s).norm_image_sub_le_of_norm_deriv_le
    (fun t i => (b (j t i)).1.differentiableAt (by norm_num)) v left_mem_uIcc right_mem_uIcc
  rw [z,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at e
  rw [mul_pow,Real.sq_sqrt p.le,sq,← mul_assoc]
  exact (le_abs_self _).trans e

#print axioms LorentzScalar.subinterval
#print axioms LorentzScalar.minimum
end LorentzScalar
