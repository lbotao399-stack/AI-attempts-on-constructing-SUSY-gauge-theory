import ChargeLimit.TiltMean

/-! Order and absolute comparison for positive normalized densities. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

lemma mean_nonneg (hr : 0 < r) (hd : Potential r V)
    (h : ∀ x ∈ closedBall 0 r, 0 ≤ f x) : 0 ≤ mean r V f :=
  div_nonneg (setIntegral_nonneg (measurable_domain _ _) fun x hx =>
    mul_nonneg (Real.exp_pos _).le (h x (radius hr hx))) (hd.positive hr).le

lemma mean_mono (hr : 0 < r) (hd : Potential r V) (hf : Regular r f) (hg : Regular r g)
    (he : ∀ x ∈ closedBall 0 r, f x ≤ g x) : mean r V f ≤ mean r V g := by
  rw [← sub_nonneg,← mean_sub hr hd hg hf]
  exact mean_nonneg hr hd fun x hx => sub_nonneg.mpr (he x hx)

lemma mean_bound (hr : 0 < r) (hd : Potential r V) (hf : Regular r f) (hg : Regular r g)
    (he : ∀ x ∈ closedBall 0 r, |f x| ≤ g x) : |mean r V f| ≤ mean r V g := by
  have hh : Regular r (fun x => -1 * f x) := fun x hx => continuousAt_const.mul (hf x hx)
  have hu := mean_mono hr hd hh hg fun x hx => by
    simpa using (neg_le_abs (f x)).trans (he x hx)
  rw [mean_scale,neg_one_mul] at hu
  exact abs_le.mpr ⟨neg_le.mp hu,mean_mono hr hd hf hg fun x hx =>
    (le_abs_self _).trans (he x hx)⟩

lemma mean_bounded (hr : 0 < r) (hd : Potential r V) (hf : Regular r f) {C : ℝ}
    (he : ∀ x ∈ closedBall 0 r, |f x| ≤ C) : |mean r V f| ≤ C :=
  (mean_bound hr hd hf (g:=fun _ => C) (fun _ _ => continuousAt_const) he).trans_eq
    (mean_const hr hd C)

end ChargeLimit.Brascamp.Mesh
