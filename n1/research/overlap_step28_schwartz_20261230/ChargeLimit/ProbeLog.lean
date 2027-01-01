import ChargeLimit.ProbeSecant

/-! Elementary control of the real logarithm and exact normalization of the finite-temperature rate. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}
variable {J : Constants H} {t u : ℝ} {Z : Chart.Field N} {U : GaugeField N}


def band := min 1 (1 / (12 * factor))
lemma band_pos : 0 < band := lt_min zero_lt_one (div_pos one_pos (mul_pos (by norm_num) factor_pos))
lemma band_one : band ≤ 1 := min_le_left _ _

def lnRate (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (t : ℝ) :=
  -Real.log (normalized β c V) / t^2

lemma log_bound {y : ℝ} (h : 1/2 ≤ y) :
    |-Real.log y + (y-1)| ≤ 2 * |y-1|^2 := by
  have hp : 0 < y := by linarith
  have hi := Real.one_sub_inv_le_log_of_pos hp
  have hl := Real.log_le_sub_one_of_pos hp
  rw [abs_of_nonneg (by linarith : 0 ≤ -Real.log y + (y-1)),sq_abs]
  apply le_trans (b:=(y-1)^2 / y)
  · rw [le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hi hp.le, inv_mul_cancel₀ hp.ne']
  rw [div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (y-1))]

lemma ln_eq (hb : 0 < β) (hc : IsCutoff c) (t : ℝ) (hy : 0 < normalized β c V) :
    lnRate β c V t = β/4 * (Laplace.rate β c V - Optimum.minimum V) / t^2 := by
  have hp := positive β hc N
  have hd : 0 < normMass β c V := (div_pos_iff_of_pos_right hp).mp hy
  have hv : 0 < partition β c V := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hd
  rw [lnRate,normalized,Real.log_div hd.ne' hp.ne',normMass,Real.log_mul
    (Real.exp_pos _).ne' hv.ne',Laplace.rate,exact_density β hc,exact_density β hc,
    Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_mul (Real.exp_pos _).ne' hv.ne',
    Real.log_exp,Real.log_exp]
  congr 1
  field_simp
  ring

lemma Regime.nonzero (h : Regime J β N) (p : Test J V X W D t)
    (hsmall : J.rate N * D * |t| ≤ band) : 1/2 ≤ normalized β c V := by
  let x := J.rate N * D * |t|
  have h1 : x ≤ 1 := hsmall.trans band_one
  have h0 : 0 ≤ x := mul_nonneg (mul_nonneg (zero_le_one.trans (J.large _)) p.ray.nonneg)
    (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (pow_le_of_le_one h0 h1 (by decide : (2:ℕ) ≠ 0))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) factor_pos.le)
  have h3 : x * (12 * factor) ≤ 1 := (le_div_iff₀ (mul_pos (by norm_num) factor_pos)).mp
    (hsmall.trans (min_le_right _ _))
  have h4 : |normalized β c V - 1| ≤ 6*factor*x^2 := h.change p
  linarith [(abs_le.mp h4).1]

end ChargeLimit.Laplace.Probe
