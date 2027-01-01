import ChargeLimit.ProbeRange

/-! A volume-explicit equicontinuity bound for both signs of the ray parameter. -/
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


lemma Regime.ray (h : Regime J β N) (hm : 1 ≤ M) (hc : Curves r M)
    (ht : t ≠ 0) (hu : u ≠ 0)
    (hz : |t| * extent A < radius J r M) (hy : |u| * extent A < radius J r M) :
    |rateShift β c (Tree.lift A) t - rateShift β c (Tree.lift A) u| ≤
      expense * (J.scale * M)^3 * extent A ^3 * (|t| + |u|) := by
  obtain ⟨X,hx,h1,he⟩ := at_ray h hm hc ht hz
  obtain ⟨Z,hz,h2,hf⟩ := at_ray h hm hc hu hy
  rw [← he,← hf]
  exact (h.logs hx hz h1 h2).trans_eq (by rw [J.rate_eq]; ring)

theorem uniform (hc : IsCutoff c) :
    ∃ a r K : ℝ, 0 < a ∧ 0 < r ∧ 0 < K ∧
    ∀ᶠ β in atTop, ∀ {N : ℕ+}, (m N:ℝ) ≤ β * a →
    ∀ (A : Tree.Links N) (t u : ℝ), t ≠ 0 → u ≠ 0 →
    |t| * extent A < r → |u| * extent A < r →
    |rateShift β c (Tree.lift A) t - rateShift β c (Tree.lift A) u| ≤
      K * extent A ^3 * (|t| + |u|) := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨r,M,hr,hm,h⟩ := curves L
  obtain ⟨H⟩ := Force.collar hc
  obtain ⟨J⟩ := constants H
  have hL := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2048) J.lim
  refine ⟨J.G.r / J.limit,radius J r M,expense * (J.scale * M)^3,div_pos J.G.pos hL,
    radius_pos J hr hm,mul_pos expense_pos (pow_pos (mul_pos J.scale_pos
      (one_pos.trans_le hm)) _),?_⟩
  filter_upwards [eventually_gt_atTop 0,J.majorized] with β hb hh
  intro N hN A t u ht hu hz hy
  refine Regime.ray (J:=J) (N:=N) ⟨hb,?_,hh N⟩ hm h ht hu hz hy
  rw [← mul_div_assoc] at hN
  exact (le_div_iff₀' hL).mp hN

end ChargeLimit.Laplace.Probe
