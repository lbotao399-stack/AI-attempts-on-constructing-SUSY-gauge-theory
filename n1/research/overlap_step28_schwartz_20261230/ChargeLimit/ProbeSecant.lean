import ChargeLimit.ProbeTest

/-! Direct comparison of centred physical secants using only undifferentiated integrands. -/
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


lemma Regime.size (h : Regime J β N) (p : Test J V X W D t) :
    |secant β c V t| ≤ (6*factor * (J.rate N*D)^2) * partition β c (1:GaugeField N) := by
  have hx := quotient_eq H β t p.actual
  rw [← hx.2]
  refine le_trans (h.integrate (K:=3 * (J.rate N*D)^2) (by positivity) (fun Y => ?_)) ?_
  · exact (h.sample p Y).size.trans_eq (by ring)
  exact le_of_eq (by ring)

theorem Regime.compare (h : Regime J β N) (p : Test J V X W D t) (q : Test J U Z W D u) :
    |secant β c V t - secant β c U u| ≤
      (4*factor * (J.rate N*D)^3 * (|t|+|u|)) * partition β c (1:GaugeField N) := by
  have hx := quotient_eq H β t p.actual
  have hz := quotient_eq H β u q.actual
  have hn := zero_le_one.trans (J.large N)
  have hd := p.ray.nonneg
  rw [← hx.2,← hz.2,← integral_sub hx.1 hz.1]
  refine le_trans (h.integrate (K:=2 * (J.rate N*D)^3 * (|t|+|u|)) (by positivity)
    (fun Y => ?_)) ?_
  · exact ((h.sample p Y).compare (h.sample q Y)).trans_eq (by ring)
  exact le_of_eq (by ring)

def normalized (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  normMass β c V / partition β c (1:GaugeField N)

lemma slope_eq (β t : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    (normalized β c V - 1) / t^2 =
      secant β c V t / partition β c (1:GaugeField N) := by
  rw [normalized,div_sub_one (positive β hc _).ne',div_right_comm]
  rfl

theorem Regime.change (h : Regime J β N) (p : Test J V X W D t) :
    |normalized β c V - 1| ≤ 6*factor * (J.rate N*D*|t|)^2 := by
  have hs : |(normalized β c V - 1) / t^2| ≤ 6*factor * (J.rate N*D)^2 := by
    rw [slope_eq β t H.valid _,abs_div,abs_of_pos (positive _ H.valid _),
      div_le_iff₀ (positive _ H.valid _)]
    exact h.size p
  rw [abs_div,abs_of_pos (sq_pos_of_ne_zero p.nz),div_le_iff₀ (sq_pos_of_ne_zero p.nz)] at hs
  rwa [mul_pow (_ * D),sq_abs,← mul_assoc]

end ChargeLimit.Laplace.Probe
