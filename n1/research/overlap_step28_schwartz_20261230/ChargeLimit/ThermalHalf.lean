import ChargeLimit.ThermalMean

/-! A less suppressed numerator still concentrates relative to the original partition. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

variable {f g : Mark N} {v w : Space N → ℝ}

def half (β : ℝ) (c : SU2 → ℝ) (v : Space N → ℝ) :=
  (∫ F, v F * heat (β/2) F ∂law (Free N)) / partition β c (1 : GaugeField N)

def ratio (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) :=
  partition (β/2) c (1 : GaugeField N) / partition β c (1 : GaugeField N)

lemma half_eq (hc : IsCutoff c) (β : ℝ) (v : Space N → ℝ) :
    half β c v = mean (β/2) c v * ratio N β c := by
  rw [half,mean,ratio,← mul_div_assoc,div_mul_cancel₀ _ (Laplace.positive _ hc N).ne']

lemma half_bound (hc : IsCutoff c) (N : ℕ+) :
    ∃ M : ℝ, ∀ᶠ β : ℝ in atTop, ‖ratio N β c‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Laplace.pre_cont hc (1 : GaugeField N)).continuousOn
  have hv (F : Space N) : prefactor c 1 F ≤ M :=
    (le_abs_self _).trans (hM F (mem_univ _))
  have hm : 0 < M := (Laplace.pre_pos hc N).trans_le (hv _)
  refine ⟨M * Laplace.constant c N,?_⟩
  filter_upwards [Laplace.comparison hc N,eventually_gt_atTop 0] with β he hb
  rw [ratio,Real.norm_eq_abs,abs_of_pos (div_pos (Laplace.positive _ hc N)
    (Laplace.positive _ hc N)),div_le_iff₀ (Laplace.positive _ hc N),mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left he hm.le)
  rw [Laplace.partition,Laplace.bulk,← integral_const_mul]
  apply integral_mono (Laplace.int_ok _ hc _) ((Laplace.heat_int _ _).const_mul M)
  intro F
  refine mul_le_mul (hv F) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hm.le
  exact mul_le_mul_of_nonneg_right (by linarith) (Laplace.nonneg _ F)

lemma bounded_ratio (hc : IsCutoff c) (N : ℕ+) :
    IsBoundedUnder (· ≤ ·) both (norm ∘ fun p => ratio N p.1 c) := by
  obtain ⟨M,hM⟩ := half_bound hc N
  exact ⟨M,large.eventually hM⟩

lemma half_large : Tendsto (fun β : ℝ => β/2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

theorem Joint.half_zero (hc : IsCutoff c) (hf : Joint f) (h : f 0 1 = 0) :
    Tendsto (fun p : ℝ × ℝ => half p.1 c (f p.2)) both (𝓝 0) := by
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1/2,p.2)) both both :=
    (half_large.comp large).prodMk small
  have he := (hf.mean_limit hc).comp ht
  rw [h,zero_div] at he
  simp only [half_eq hc]
  exact he.zero_mul_isBoundedUnder_le (bounded_ratio hc N)

theorem half_scaled (hc : IsCutoff c) (hv : Continuous v) (h : Vanishes 1 v) :
    Tendsto (fun p : ℝ × ℝ => p.1 * half p.1 c v) both (𝓝 0) := by
  have ht := ((Laplace.vanish hc hv h).comp (half_large.comp large)).const_mul 2
  simp only [Function.comp_def,pow_one,← mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    mul_zero] at ht
  simp only [half_eq hc,← mul_assoc]
  exact ht.zero_mul_isBoundedUnder_le (bounded_ratio hc N)

end ChargeLimit.Thermal
