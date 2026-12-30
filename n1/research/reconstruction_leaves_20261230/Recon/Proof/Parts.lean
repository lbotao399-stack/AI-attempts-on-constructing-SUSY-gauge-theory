import Recon.Proof.ShellTools

/-!
# The node `Parts`: partial integration over the shell
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- A function that is smooth away from zero has a smooth extension from `‖u‖ ≥ 1`. -/
theorem exists_smooth {H : E4 → ℂ} (h : ContDiffOn ℝ (⊤ : ℕ∞) H {0}ᶜ) :
    ∃ K : E4 → ℂ, ContDiff ℝ (⊤ : ℕ∞) K ∧ ∀ u, 1 ≤ ‖u‖ → K =ᶠ[nhds u] H := by
  let η (u : E4) : ℝ := Real.smoothTransition (4 * ‖u‖ ^ 2 - 1)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  refine ⟨fun u => η u * H u, contDiff_iff_contDiffAt.2 fun u => ?_, fun u hu => ?_⟩
  · by_cases hu : u = 0
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖u‖ < 1 / 2 by simp [hu])] with v hv
      have : η v = 0 := Real.smoothTransition.zero_of_nonpos (by
        have : ‖v‖ < 1 / 2 := hv
        nlinarith [norm_nonneg v])
      rw [this, ofReal_zero, zero_mul]
    · exact (ofRealCLM.contDiff.comp hη).contDiffAt.mul (h.contDiffAt (isOpen_compl_singleton.mem_nhds hu))
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 3 / 4 < ‖u‖ by linarith)] with v hv
    have : η v = 1 := Real.smoothTransition.one_of_one_le (by
      have : 3 / 4 < ‖v‖ := hv
      nlinarith)
    rw [this, ofReal_one, one_mul]

theorem parts (C : Cut) : Parts := by
  intro g H hH
  obtain ⟨K, hK, e⟩ := exists_smooth hH
  obtain ⟨hg, hg'⟩ := eval_smooth g
  have hc := ccut_smooth C
  have hK' (α) := dy_smooth (α := α) hK
  have d {f : E4 → ℂ} (h : ContDiff ℝ (⊤ : ℕ∞) f) (u) : DifferentiableAt ℝ f u := h.differentiable (by simp) u
  have w (α β) (u) : dy α (fun u => g.eval (z u) * cut u * dy β K u) u =
      g.eval (z u) * dcut α u * dy β K u + g.eval (z u) * cut u * dy α (dy β K) u := by
    rw [dy_mul (d (hg.mul hc) u) (d (hK' β) u), dy_mul (d hg u) (d hc u), hg', dcut_dy C]; ring
  have i (α β) := integral_dy (α := α) ((hg.mul hc).mul (hK' β)) ((ccut_compact C).mul_left.mul_right)
  have r (u) : g.eval (z u) * (dcut 0 u * dy 1 H u - dcut 1 u * dy 0 H u) =
      dy 0 (fun u => g.eval (z u) * cut u * dy 1 K u) u - dy 1 (fun u => g.eval (z u) * cut u * dy 0 K u) u := by
    rw [w, w, dy_comm hK]
    by_cases hu : 1 ≤ ‖u‖
    · rw [dy_congr (e u hu), dy_congr (e u hu)]; ring
    · rw [dcut_near C 0 (not_le.1 hu), dcut_near C 1 (not_le.1 hu)]; ring
  rw [integral_congr_ae (.of_forall r)]
  exact (integral_sub (i 0 1).1 (i 1 0).1).trans (by rw [(i 0 1).2, (i 1 0).2, sub_zero])

example : Cut → Parts := parts

end Recon.Free
