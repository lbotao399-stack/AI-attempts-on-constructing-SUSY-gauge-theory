import ChargeLimit.ProbeFlat

/-! A uniform second-order bound in the transverse coordinate for every fixed number of horizontal derivatives. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


variable {g : E × F → G}

lemma variation {g : E → F} (h : ContDiff ℝ ∞ g) {x y : E} {r : ℝ}
    (hB : ∀ z, ‖z - x‖ ≤ r → ‖fderiv ℝ g z‖ ≤ B) (hy : ‖y - x‖ ≤ r) :
    ‖g y - g x‖ ≤ B * ‖y - x‖ := by
  have hr := (norm_nonneg _).trans hy
  apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z _ => (D h z).differentiableAt) (fun z hz => hB z (by simpa [dist_eq_norm] using hz))
    (mem_closedBall_self hr) (by simpa [dist_eq_norm] using hy)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

lemma Vanishes.quadratic (h : Vanishes g) (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      ‖g (x,y)‖ ≤ C * ‖y‖^2 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E × F) 5).exists_bound_of_continuousOn
    (diff (diff hg)).continuous.continuousOn
  have h0 := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (by norm_num)))
  refine ⟨C,h0,fun x hx y hy => ?_⟩
  have h1 : ∀ z, ‖z - (x,(0:F))‖ ≤ ‖y‖ → ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C := by
    intro z hz
    apply hC
    rw [mem_closedBall, dist_zero_right]
    have hh : ‖(x,(0:F))‖ ≤ 1 := by simpa using hx
    exact (norm_le_norm_sub_add z (x,(0:F))).trans (by linarith)
  have h2 : ∀ z, ‖z - (x,(0:F))‖ ≤ ‖y‖ → ‖fderiv ℝ g z‖ ≤ C * ‖y‖ := by
    intro z hz
    simpa only [(h x).2,sub_zero] using
      (variation (diff hg) h1 hz).trans (mul_le_mul_of_nonneg_left hz h0)
  have ht := variation hg h2 (y:=(x,y)) (by simp)
  simpa [Prod.mk_sub_mk,(h x).1,pow_two,mul_assoc] using ht

lemma Vanishes.estimate (n : ℕ) (h : Vanishes g) (hg : ContDiff ℝ ∞ g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ y : F, ‖y‖ ≤ 4 →
      ‖iteratedFDeriv ℝ n (fun z => g (z,y)) x‖ ≤ C * ‖y‖^2 := by
  induction n generalizing G with
  | zero => simpa only [norm_iteratedFDeriv_zero] using h.quadratic hg
  | succ n ih =>
    obtain ⟨C,hC,he⟩ := ih (h.horizontally hg) (horiz_smooth hg)
    refine ⟨C,hC,fun x hx y hy => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,← horiz_eq hg y]
    exact he x hx y hy

end ChargeLimit.Laplace.Probe
