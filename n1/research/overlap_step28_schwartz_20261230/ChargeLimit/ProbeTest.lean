import ChargeLimit.ProbeIntegral

/-! Finite-temperature test points and an integral bound measured in units of the vacuum mass. -/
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

structure Regime (J : Constants H) (β : ℝ) (N : ℕ+) : Prop where
  pos : 0 < β
  volume : J.limit * (m N:ℝ) ≤ β * J.G.r
  tail : (∫ Y, major J.R β Y ∂law (Free N)) ≤ partition β c (1:GaugeField N)

structure Test (J : Constants H) (V : GaugeField N) (X W : Chart.Field N) (D t : ℝ) : Prop where
  actual : field X = fill V (Fluctuation.center V)
  ray : Tangent X W D t
  nz : t ≠ 0
  small : J.rate N * D * |t| ≤ 1

lemma Regime.sample (h : Regime J β N) (p : Test J V X W D t) (Y : Links (Free N)) :
    Sample (turns N) (raw H β Y) X W D (price J.R β c Y) (J.rate N) t := by
  refine ⟨p.ray,J.large N,p.nz,p.small,fun z hz => J.tame ?_ h.pos h.volume Y⟩
  rw [mul_comm |t| D] at hz
  exact (mul_le_mul_of_nonneg_left hz (zero_le_one.trans (J.large N))).trans (by
    rw [← mul_assoc]; exact p.small)

lemma Regime.integrate (h : Regime J β N) {f : Links (Free N) → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ Y, |f Y| ≤ price J.R β c Y * K) :
    |∫ Y, f Y ∂law (Free N)| ≤ 2*factor * K * partition β c (1:GaugeField N) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((price_int J.R β H.valid N).mul_const K)
    (Eventually.of_forall fun Y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact hf Y
  rw [integral_mul_const,mul_right_comm (2*factor)]
  exact mul_le_mul_of_nonneg_right (price_bound J.R β H.valid N h.tail) hK

end ChargeLimit.Laplace.Probe
