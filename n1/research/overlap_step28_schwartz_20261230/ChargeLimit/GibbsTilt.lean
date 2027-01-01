import ChargeLimit.GibbsDenominator

/-! An exponential moment of total squared displacement is bounded by the product of one-link integrals. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {a A b : ℝ} {hc : IsCutoff c}

def raised (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (G : Links (Free N)) (t : ℝ)
    (F : Links (Free N)) := weight β c V F * Real.exp (t * distSq F G)

def tilt (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (G : Links (Free N)) (t : ℝ) :=
  ∫ F, raised β c V G t F ∂law (Free N)

lemma raised_int (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) (G : Links (Free N)) (t : ℝ) :
    Integrable (raised β c V G t) (law (Free N)) :=
  ((TreeHaar.cont β hc V).mul (continuous_const.mul (dist_cont G)).rexp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma plain (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) (G : Links (Free N)) (hs : 0 ≤ s) :
    TreeHaar.density β c V ≤ tilt β c V G s := by
  apply integral_mono (TreeHaar.integrable β hc V) (raised_int hc β V G s)
  intro F
  exact le_mul_of_one_le_right (weight_nonneg hc _ _ _) (Real.one_le_exp (mul_nonneg hs (dist_nonneg F G)))

lemma Pinned.raised (h : Pinned β hc V a A b G) (F : Links (Free N)) :
    Gibbs.raised β c V G (a/2*β) F ≤
      peak β hc V * Real.exp (-(a/2*β)*distSq F G) := by
  refine (mul_le_mul_of_nonneg_right (h.high F) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,show -a*β*distSq F G + a/2*β*distSq F G =
    -(a/2*β)*distSq F G by ring]

theorem Pinned.tilt (h : Pinned β hc V a A b G) :
    Gibbs.tilt β c V G (a/2*β) ≤ peak β hc V * (gaussian (a/2*β))^m N := by
  have hi : Integrable (fun F => Real.exp (-(a/2*β)*distSq F G)) (law (Free N)) :=
    (continuous_const.mul (dist_cont G)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he := integral_mono (raised_int hc β V G (a/2*β)) (hi.const_mul _) h.raised
  rw [integral_const_mul,product] at he
  exact he

end ChargeLimit.Gibbs
