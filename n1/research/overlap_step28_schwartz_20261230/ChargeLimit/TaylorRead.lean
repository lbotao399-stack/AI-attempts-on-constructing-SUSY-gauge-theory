import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic

/-! Recovering a value on the complex unit disk from a *sequence*
of real samples. The series coefficients are successive limits of
divided differences. No derivative data are supplied as inputs. -/
noncomputable section
open Filter Function FormalMultilinearSeries
open scoped Topology NNReal
namespace ChargeLimit.Ordered

def node (n : ℕ) : ℝ := 1 / ((n:ℝ)+1+1)

lemma node_pos (n : ℕ) : 0 < node n := by unfold node; positivity
lemma node_lt (n : ℕ) : node n < 1 := by
  unfold node
  exact div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])

lemma nodes_tend : Tendsto (fun n => (node n:ℂ)) atTop (𝓝 0) := by
  have h : Tendsto node atTop (𝓝 0) := by
    unfold node
    simpa [Function.comp_def] using!
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using! Complex.continuous_ofReal.continuousAt.tendsto.comp h

def divided (a : ℕ → ℂ) (n : ℕ) : ℂ := (a n - limUnder atTop a) / node n
def coefficient (a : ℕ → ℂ) (k : ℕ) := limUnder atTop (divided^[k] a)
def read (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k, z^k * coefficient a k

structure Recovers (a : ℕ → ℂ) (z v : ℂ) : Prop where
  limits : ∀ k, Tendsto (divided^[k] a) atTop (𝓝 (coefficient a k))
  series : HasSum (fun k => z^k * coefficient a k) v

theorem Recovers.eq {a : ℕ → ℂ} {z v : ℂ} (h : Recovers a z v) : read a z = v := h.series.tsum_eq

variable {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}

lemma divided_iterate (hp : HasFPowerSeriesAt f p 0) (k : ℕ) :
    divided^[k] (fun n => f (node n)) =
      fun n => (swap dslope (0:ℂ))^[k] f (node n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hd := hp.has_fpower_series_iterate_dslope_fslope k
    have ht := hd.continuousAt.tendsto.comp nodes_tend
    rw [iterate_succ_apply',ih,iterate_succ_apply']
    funext n
    rw [swap,dslope_of_ne _ (by exact_mod_cast (node_pos n).ne'),slope_def_field,sub_zero]
    exact congrArg (fun c => ((swap dslope (0:ℂ))^[k] f (node n) - c) / node n) ht.limUnder_eq

lemma coefficient_limit (hp : HasFPowerSeriesAt f p 0) (k : ℕ) :
    Tendsto (divided^[k] (fun n => f (node n))) atTop (𝓝 (p.coeff k)) := by
  rw [divided_iterate hp]
  have hd := hp.has_fpower_series_iterate_dslope_fslope k
  have he : (swap dslope (0:ℂ))^[k] f 0 = p.coeff k := by
    rw [← hd.coeff_zero 1,← coeff,coeff_iterate_fslope,zero_add]
  rw [← he]
  exact hd.continuousAt.tendsto.comp nodes_tend

theorem disk_read (h : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    Recovers (fun n => f (node n)) z (f z) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  let R : ℝ≥0 := ⟨r,(norm_nonneg _).trans hr.le⟩
  have hR : 0 < R := (norm_nonneg _).trans_lt hr
  have hp := (h.mono (Metric.closedBall_subset_ball hr')).hasFPowerSeriesOnBall (R:=R) hR
  have ht := coefficient_limit hp.hasFPowerSeriesAt
  have he (k : ℕ) : coefficient (fun n => f (node n)) k = _ := (ht k).limUnder_eq
  constructor
  · intro k
    rw [he]
    exact ht k
  · simp_rw [he]
    have hmem : z ∈ Metric.eball (0:ℂ) R := by
      rw [Metric.eball_coe,Metric.mem_ball,dist_zero_right]
      exact hr
    simpa only [apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] using hp.hasSum hmem

end ChargeLimit.Ordered
