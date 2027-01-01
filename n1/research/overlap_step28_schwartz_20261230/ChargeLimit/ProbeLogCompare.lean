import ChargeLimit.ProbeLog

/-! Uniform equicontinuity estimate for the logarithmic secants, valid all the way down to arbitrarily small probes. -/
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


def charge := 2*(6*factor)^2
def expense := charge + 4*factor
lemma expense_pos : 0 < expense := add_pos_of_nonneg_of_pos
  (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_pos (by norm_num) factor_pos)

lemma Regime.log_error (h : Regime J β N) (p : Test J V X W D t)
    (hp : J.rate N * D * |t| ≤ band) :
    |lnRate β c V t + secant β c V t / partition β c (1:GaugeField N)| ≤
      charge * (J.rate N * D)^3 * |t| := by
  rw [lnRate,← slope_eq β t H.valid,← add_div,abs_div,
    abs_of_pos (sq_pos_of_ne_zero p.nz),div_le_iff₀ (sq_pos_of_ne_zero p.nz)]
  refine (log_bound (h.nonzero p hp)).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (h.change p) 2) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  have hn := zero_le_one.trans (J.large N)
  have hd := p.ray.nonneg
  have ha : 0 ≤ charge := mul_nonneg (by norm_num) (sq_nonneg _)
  have hh := mul_le_of_le_one_right
    (show 0 ≤ charge * (J.rate N * D)^3 * |t| * t^2 by positivity) p.small
  refine le_trans ?_ hh
  rw [← sq_abs t]
  unfold charge
  exact le_of_eq (by ring)

theorem Regime.logs (h : Regime J β N) (p : Test J V X W D t) (q : Test J U Z W D u)
    (hp : J.rate N * D * |t| ≤ band) (hq : J.rate N * D * |u| ≤ band) :
    |lnRate β c V t - lnRate β c U u| ≤
      expense * (J.rate N * D)^3 * (|t| + |u|) := by
  have hh : |secant β c V t / partition β c (1:GaugeField N) -
      secant β c U u / partition β c (1:GaugeField N)| ≤
      4*factor * (J.rate N*D)^3 * (|t| + |u|) := by
    rw [← sub_div,abs_div,abs_of_pos (positive _ H.valid _),div_le_iff₀ (positive _ H.valid _)]
    exact h.compare p q
  have ht := abs_le.mp (h.log_error p hp)
  have hu := abs_le.mp (h.log_error q hq)
  rw [abs_le] at hh ⊢
  unfold expense
  constructor <;> linarith only [hh,ht,hu]

end ChargeLimit.Laplace.Probe
