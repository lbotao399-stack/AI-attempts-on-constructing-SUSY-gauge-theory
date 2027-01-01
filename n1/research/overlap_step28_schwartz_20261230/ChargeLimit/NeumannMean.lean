import ChargeLimit.NeumannLine

/-! A two-scale mean value argument for singularly rescaled forward differences. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}

omit [Fintype I] in
lemma scaled {L : ℝ} {b : ℝ → ℝ} (i : I)
    (hb : ∀ h, 0 < h → b h ≠ 0)
    (hd : ∀ᶠ p in approach x, ∀ s ∈ Icc 0 p.1,
      HasDerivAt (fun t => F p.1 (move p.2 t i)) (b p.1 * G p.1 (move p.2 s i)) s)
    (hg : Tendsto (fun p : ℝ × Space I => G p.1 p.2) (approach x) (𝓝 L)) :
    Tendsto (fun p : ℝ × Space I => (F p.1 (move p.2 p.1 i) - F p.1 p.2) / (p.1 * b p.1))
      (approach x) (𝓝 L) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc := segment (x:=x) (P:=fun h z => dist (G h z) L < ε) i
    (Metric.tendsto_nhds.mp hg ε hε)
  filter_upwards [positive x,hd,hc] with p hp hh hs
  obtain ⟨s,hu,he⟩ := exists_hasDerivAt_eq_slope (fun t => F p.1 (move p.2 t i))
    (fun t => b p.1 * G p.1 (move p.2 t i)) hp
    (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
    (fun t ht => hh t (Ioo_subset_Icc_self ht))
  rw [show move p.2 0 i = p.2 by simp [move],sub_zero] at he
  rw [div_mul_eq_div_div,← he,mul_div_cancel_left₀ _ (hb _ hp)]
  exact hs s (Ioo_subset_Icc_self hu)

def delta (f : Space I → ℝ) (i : I) (h : ℝ) (x : Space I) :=
  (f (move x h i) - f x) / h

def partialAt (f : Space I → ℝ) (i : I) (x : Space I) := fderiv ℝ f x (axis i)

lemma partial_cont (i : I) (hf : ContDiffAt ℝ 1 f x) : ContinuousAt (partialAt f i) x :=
  ((hf.fderiv_right (m:=0) (by norm_num)).clm_apply
    (contDiffAt_const (c:=axis i))).continuousAt

lemma forward (i : I) (hf : ContDiffAt ℝ 1 f x) :
    Tendsto (fun p : ℝ × Space I => delta f i p.1 p.2) (approach x) (𝓝 (partialAt f i x)) := by
  have hd := segment (x:=x) (P:=fun _ z => ContDiffAt ℝ 1 f z) i
    ((site x).eventually (hf.eventually (by simp)))
  suffices Tendsto (fun p : ℝ × Space I => (f (move p.2 p.1 i) - f p.2) / (p.1 * 1))
      (approach x) (𝓝 (partialAt f i x)) by simpa [delta] using this
  refine scaled (F:=fun _ => f) (G:=fun _ => partialAt f i) (b:=fun _ => 1) i
    (fun _ _ => one_ne_zero) ?_ ((partial_cont i hf).tendsto.comp (site x))
  filter_upwards [hd] with p hp
  intro s hs
  rw [one_mul]
  exact ((hp s hs).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
    (line_deriv p.2 i s)

end ChargeLimit.Brascamp.Mesh
