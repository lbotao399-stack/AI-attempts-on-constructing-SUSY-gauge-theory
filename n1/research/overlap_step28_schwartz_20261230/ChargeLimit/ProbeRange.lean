import ChargeLimit.ProbeBranch

/-! A single scale controls the logarithm, the minimizing branch and the analytic derivative estimates. -/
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
open Chart (Bounds encode)
open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_small data classical Control)
open ComplexLink (length_nonneg length_sq length_norm length_scale)
open Fluctuation (center rateShift shift)
variable {A : Tree.Links N} {L : Bounds c} {M : ℝ}


def extent (A : Tree.Links N) := (m N:ℝ) * ComplexLink.length A

lemma extent_nonneg (A : Tree.Links N) : 0 ≤ extent A :=
  mul_nonneg (m_pos _).le (length_nonneg _)

lemma length_le (A : Tree.Links N) : ComplexLink.length A ≤ extent A :=
  le_mul_of_one_le_left (length_nonneg _) (m_one _)

lemma Constants.scale_pos (J : Constants H) : 0 < J.scale :=
  lt_of_lt_of_le (mul_pos (by norm_num) J.bpos) J.scale_ge

lemma Constants.rate_eq (J : Constants H) (M : ℝ) (A : Tree.Links N) :
    J.rate N * (M * ComplexLink.length A) = J.scale * M * extent A := by
  unfold extent Constants.rate
  ring

def radius (J : Constants H) (r M : ℝ) := min r (band / (J.scale * M))

lemma radius_pos (J : Constants H) (hr : 0 < r) (hm : 1 ≤ M) : 0 < radius J r M :=
  lt_min hr (div_pos band_pos (mul_pos J.scale_pos (one_pos.trans_le hm)))

lemma at_ray (h : Regime J β N) (hm : 1 ≤ M) (hc : Curves r M)
    (ht : t ≠ 0) (hz : |t| * extent A < radius J r M) :
    ∃ X : Chart.Field N,
      Test J (Tree.lift A t) X (velocity A) (M * ComplexLink.length A) t ∧
      J.rate N * (M * ComplexLink.length A) * |t| ≤ band ∧
      lnRate β c (Tree.lift A t) t = rateShift β c (Tree.lift A) t := by
  obtain ⟨hr,hl⟩ := lt_min_iff.mp hz
  obtain ⟨X,hx,hu⟩ := hc A t
    ((mul_le_mul_of_nonneg_left (length_le _) (abs_nonneg _)).trans_lt hr)
  have hsmall : J.rate N * (M * ComplexLink.length A) * |t| ≤ band := by
    rw [J.rate_eq,mul_assoc, mul_comm (extent A)]
    exact ((lt_div_iff₀' (mul_pos J.scale_pos (one_pos.trans_le hm))).mp hl).le
  let p : Test J (Tree.lift A t) X (velocity A) (M * ComplexLink.length A) t :=
    ⟨hx,hu,ht,hsmall.trans band_one⟩
  exact ⟨X,p,hsmall,ln_eq h.pos H.valid _ ((by norm_num : (0:ℝ) < 1/2).trans_le
    (h.nonzero p hsmall))⟩

end ChargeLimit.Laplace.Probe
