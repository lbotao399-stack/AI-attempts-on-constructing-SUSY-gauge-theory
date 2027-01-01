import ChargeLimit.ThermalJoint

/-! Uniformity for continuous families as the field and inverse temperature vary independently. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

variable {f g : Mark N} {v w : Space N → ℝ}

lemma mean_le (hc : IsCutoff c) (hv : Continuous v) {B : ℝ}
    (h : ∀ F, |v F| ≤ B) (β : ℝ) :
    |mean β c v| ≤ B * mean β c (fun _ : Space N => 1) := by
  rw [← Laplace.scale_mean]
  exact Laplace.mono hc β hv continuous_const (fun F => by simpa using h F)

lemma mean_bound (hc : IsCutoff c) (N : ℕ+) :
    ∃ B > (0:ℝ), ∀ᶠ β : ℝ in atTop, mean β c (fun _ : Space N => 1) < B := by
  have ht := Laplace.concentrate hc
    (show Continuous (fun _ : Space N => (1:ℝ)) from continuous_const)
  generalize (1:ℝ) / prefactor c (1:GaugeField N) 1 = a at ht
  refine ⟨|a|+1,by positivity,ht.eventually (gt_mem_nhds ?_)⟩
  linarith [le_abs_self a]

lemma Joint.difference (hc : IsCutoff c) (hf : Joint f) :
    Tendsto (fun p : ℝ × ℝ => mean p.1 c (f p.2) - mean p.1 c (f 0)) both (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := mean_bound hc N
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hd := div_pos hδ hB
  filter_upwards [large.eventually h,small.eventually (hf.uniform hd)] with p hb he
  rw [Real.dist_eq,sub_zero,← Laplace.sub _ _ (hf.slice p.2) (hf.slice 0)]
  have hg : Continuous (fun F => f p.2 F - f 0 F) := (hf.slice p.2).sub (hf.slice 0)
  exact (mean_le hc hg (fun F => (he F).le) p.1).trans_lt
    ((mul_lt_mul_of_pos_left hb hd).trans_eq (div_mul_cancel₀ _ hB.ne'))

theorem Joint.mean_limit (hc : IsCutoff c) (hf : Joint f) :
    Tendsto (fun p : ℝ × ℝ => mean p.1 c (f p.2)) both
      (𝓝 (f 0 1 / prefactor c (1:GaugeField N) 1)) := by
  have h := (hf.difference hc).add ((Laplace.concentrate hc (hf.slice 0)).comp large)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using h

end ChargeLimit.Thermal
