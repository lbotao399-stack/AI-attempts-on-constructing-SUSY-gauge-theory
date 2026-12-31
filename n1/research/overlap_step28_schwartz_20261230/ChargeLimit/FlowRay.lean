import ChargeLimit.FlowUnique
import ChargeLimit.FlowDualCone

/-! Along an arbitrarily long future ray, contractivity controls
the analytic continuation of each nonzero character amplitude. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

variable {K L : Flow E} {t : ℝ}

open Tubes Physical

theorem ray_mem {y : X} {u : ℝ} (ht : 0 < t) (hy : weakFuture y) (hu : 0 ≤ u) :
    straight (tick t) y (u*I) ∈ future := by
  have he : vectorIm (((u:ℂ)*I) • coord y) = u • y := by ext; simp [vectorIm,coord]
  change strictFuture (vectorIm (tick t + _))
  rw [vectorIm_add,tick_im,he]
  exact future_add (time_future ht) (weak_closed_smul hy hu)

lemma bounded_amplitude {a M c : ℝ} (hm : 0 ≤ M) (hc : 0 < c)
    (h : ∀ u : ℝ, 0 ≤ u → Real.exp (-a*u) * c ≤ M) : 0 ≤ a := by
  by_contra! ha
  have hap := neg_pos.mpr ha
  have hh := h (M / c / -a) (by positivity)
  rw [mul_div_cancel₀ _ hap.ne'] at hh
  have he := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (M / c)) hc.le).trans hh
  rw [add_mul,div_mul_cancel₀ _ hc.ne',one_mul] at he
  linarith

theorem Realizes.ray (h : Realizes R K) (ht : 0 < t) (hw : R.Wave φ p)
    (g : EndOp E →L[ℂ] ℂ) (hg : ∀ b : R.algebra, g b.val = φ b)
    {y : X} {w : ℂ} (hz : straight (tick t) y w ∈ future) :
    g (K.act (straight (tick t) y w)) =
      exp (I * (lorentzForm p y : ℂ) * w) * φ (h.heat ht) := by
  let F := fun s : ℂ => exp (I * (lorentzForm p y : ℂ) * s) * φ (h.heat ht)
  have hd : Differentiable ℂ F := by unfold F; fun_prop
  refine identify (along_line K g (tick_future ht) hz)
    (show AnalyticOnNhd ℂ F (segment ℝ 0 w) from fun _ _ => hd.analyticAt _) ?_
  intro r
  rw [straight,← coord_scale]
  change g (K.move t (r • y)) = F r
  rw [h.front ht]
  refine (hg (R.unitary (r • y) * h.heat ht)).trans ?_
  rw [map_mul,hw]
  erw [lorentz_scale p y r,ofReal_mul]
  unfold F
  ring_nf

end ChargeLimit.Heat
