import ChargeLimit.FourthRules

/-! Restriction to a unit direction, stability of derivatives and exact use of the cutoff plateau. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Laplace.Probe (residual residual_smooth residual_vanishes compact pull)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ} {m : ℕ}

variable {Y : E} {s t : ℝ}

lemma Through.ray (h : Through m f (s • Y) A K) (hy : ‖Y‖ ≤ 1) :
    Through m (fun t : ℝ => f (t • Y)) s A K := by
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight Y
  have ht : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro t
    change ‖t • Y‖ ≤ _
    rw [norm_smul,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  exact Through.read (g:=f) ht h

lemma Through.flat (hf : ContDiff ℝ ∞ f) (he : f =ᶠ[𝓝 x] (fun _ => 1)) :
    Through m f x 1 0 := by
  refine ⟨hf,zero_le_one,le_rfl,fun n _ => ?_⟩
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  by_cases h : n = 0
  · subst n
    simp [norm_iteratedFDeriv_zero]
  rw [iteratedFDeriv_const_of_ne h,zero_pow h]
  simp

lemma Through.second (h : Through 4 f x A 1) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A := by
  have hh := h.norm 2 (by decide)
  rwa [← norm_iteratedFDeriv_fderiv (n:=1),norm_iteratedFDeriv_one,one_pow,mul_one] at hh

lemma Through.drift (h : ∀ z, ‖z‖ ≤ ‖x‖ → Through 4 f z A 1) :
    ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f 0‖ + A*‖x‖ := by
  have he := Laplace.Probe.variation (Laplace.Probe.diff (h x le_rfl).smooth)
    (x:=0) (y:=x) (r:=‖x‖) (B:=A)
    (fun z hz => (h z (by rwa [sub_zero] at hz)).second) (by rw [sub_zero])
  rw [sub_zero] at he
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; gcongr)

end ChargeLimit.BoxLaw
