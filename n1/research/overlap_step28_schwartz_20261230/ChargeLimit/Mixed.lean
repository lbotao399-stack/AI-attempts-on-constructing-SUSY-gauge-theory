import ChargeLimit.Grid
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! The extra inverse power of the radius in the local error comes from
two independent zeroes. All seminorm constants will be taken on compact
parameter sets *after recentering each tile*. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ChargeLimit
variable {E P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem smooth_partial {f : P → E → F}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun x : P × E => fderiv ℝ (f x.1) x.2) := by
  apply ContDiff.fderiv (f:=fun x : P × E => f x.1) (g:=Prod.snd) (m:=∞)
  · exact h.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  · exact contDiff_snd
  · simp

theorem smooth_jets {f : P → E → F}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    ContDiff ℝ ∞ (fun x : P × E => iteratedFDeriv ℝ j (f x.1) x.2) := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp h
  | succ j ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F).symm.contDiff.comp
      (smooth_partial (f:=fun p => iteratedFDeriv ℝ j (f p)) ih)

/-- Uniform mixed difference estimate in a Banach-valued family. The
parameter p includes the rescaled cell centre and the derivative evaluation
point. The function is smooth on the ambient product, and K is just compact. -/
theorem mixed {K : Set P} (hK : IsCompact K) {f : P → ℝ → Spatial → E}
    (df : ContDiff ℝ ∞ (fun x : (P × ℝ) × Spatial => f x.1.1 x.1.2 x.2))
    (h₀ : ∀ p s, f p s 0 = 0) (h₁ : ∀ p a, f p 0 a = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ s ∈ Icc (0:ℝ) 1, ∀ a : Spatial, ‖a‖ ≤ 1 →
      ‖f p s a‖ ≤ C * s * ‖a‖ := by
  let D (p : P) (s : ℝ) (a : Spatial) := fderiv ℝ (f p s) a
  have dD : ContDiff ℝ ∞ (fun y : (P × Spatial) × ℝ => D y.1.1 y.2 y.1.2) :=
    (smooth_partial (f:=fun x : P × ℝ => f x.1 x.2) df).comp
      ((contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd)
  have dD' := smooth_partial (f:=fun y : P × Spatial => fun s => D y.1 s y.2) dD
  obtain ⟨C,hC⟩ := ((hK.prod (isCompact_closedBall (0:Spatial) 1)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn dD'.continuous.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro p hp s hs a ha
  have hD (b : Spatial) (hb : b ∈ closedBall (0:Spatial) 1) :
      ‖D p s b‖ ≤ max C 0 * s := by
    have hd : ContDiff ℝ ∞ (fun t : ℝ => D p t b) :=
      dD.comp ((contDiff_const (c:=(p,b))).prodMk contDiff_id)
    have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜:=ℝ) (f:=fun t => D p t b)
      (fun _ _ => hd.differentiable (by simp) _)
      (fun t ht => (hC ((p,b),t) ⟨⟨hp,hb⟩,ht⟩).trans (le_max_left C 0))
      (left_mem_Icc.mpr zero_le_one) hs
    have hz : D p 0 b = 0 := by
      unfold D
      rw [show f p 0 = fun _ => 0 from funext (h₁ p)]
      simp
    simpa only [hz,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] using h
  have hf : ContDiff ℝ ∞ (f p s) := df.comp ((contDiff_const (c:=(p,s))).prodMk contDiff_id)
  have ht := (convex_closedBall (0:Spatial) (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=f p s) (fun _ _ => hf.differentiable (by simp) _) hD
    (mem_closedBall_self zero_le_one) (show a ∈ closedBall (0:Spatial) 1 by simpa using ha)
  simpa only [h₀,sub_zero] using ht

end ChargeLimit
