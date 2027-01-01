import ChargeLimit.GaugeRateBounds
import ChargeLimit.GaugeRateSmall

/-! Finite-volume Laplace principle on the positive-cutoff support and the exact ratio to the cold coarse density. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {a b : ℝ}

def free (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) := -Real.log (partition β c V) / β

def rate (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  (4/β) * (Real.log (TreeHaar.density β c (1 : GaugeField N)) - Real.log (TreeHaar.density β c V))

lemma affine {d : ℝ} (hd : 0 < d) (a : ℝ) :
    Tendsto (fun β : ℝ => -Real.log (d * Real.exp (-β*a)) / β) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x:=Real.log d)).div_atTop (tendsto_id (α:=ℝ))
  have ht := (tendsto_const_nhds (x:=a)).sub h
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hb
  rw [Real.log_mul hd.ne' (Real.exp_pos _).ne',Real.log_exp,id_eq]
  field_simp
  ring

theorem free_limit (hc : IsCutoff c) (h : Available c V) :
    Tendsto (fun β => free β c V) atTop (𝓝 (bottom c V)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h0 := affine (h.partition_pos hc 0) (bottom c V)
    filter_upwards [h0.eventually (lt_mem_nhds hx),eventually_gt_atTop 0] with β he hb
    exact he.trans_le (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (h.partition_pos hc β) (upper_exp hc V hb.le))) hb.le)
  intro x hx
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  obtain ⟨d,hd,he⟩ := lower_exp hc h hy
  filter_upwards [(affine hd y).eventually (gt_mem_nhds hyx),eventually_gt_atTop 0] with β ht hb
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (neg_le_neg (Real.log_le_log (mul_pos hd (Real.exp_pos _)) (he β hb.le))) hb.le) ht

lemma cold_bottom (hc : IsCutoff c) (N : ℕ+) : bottom c (1 : GaugeField N) = 0 := by
  have he : Optimum.Minimizes (1 : GaugeField N) 1 :=
    ⟨Optimum.trivial N,fun U _ => (Optimum.cold _).trans_le (Optimum.nonnegative U)⟩
  rw [attained hc he (Optimum.cold_positive hc _ _),← he.value,Optimum.cold,zero_div]

theorem rate_eq (hc : IsCutoff c) (h : Available c V) (β : ℝ) :
    rate β c V = 4 * (free β c V - free β c (1 : GaugeField N)) := by
  rw [rate,exact_density β hc,exact_density β hc,Real.log_mul (Real.exp_pos _).ne'
    (positive β hc N).ne',Real.log_mul (Real.exp_pos _).ne' (h.partition_pos hc β).ne',free,free]
  ring

theorem rate_limit (hc : IsCutoff c) (h : Available c V) :
    Tendsto (fun β => rate β c V) atTop (𝓝 (4 * bottom c V)) := by
  have h0 : Available c (1 : GaugeField N) := ⟨1,pre_pos hc N⟩
  have ht := ((free_limit hc h).sub (free_limit hc h0)).const_mul 4
  rw [cold_bottom hc,sub_zero] at ht
  exact ht.congr' (Eventually.of_forall fun β => (rate_eq hc h β).symm)

end ChargeLimit.Laplace
