import ChargeLimit.FitObserved

/-! The calibrated equation can be tested directly by a product of physical densities without logarithms. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}
variable {a₀ m d q z x : ℝ} {f : ℝ → ℝ}
variable {u : α → ℝ} {Q : ℝ}

lemma Channel.observed_iff (p : Channel) (h₀ : Live β c i j N 0) (ht : Live β c i j N t)
    (hp : 0 < β) (hz : t ≠ 0) (n₀ : 4 ≤ N.val) (e : i ≠ j) (q : ℝ) :
    p.observed c i j N t β = q ↔
    p.ratio β c i j N t = Real.exp (-q * t^2 * schurCost i j N) := by
  have hv := (p.formula h₀ ht hp hz).1
  have hs := (AxialSchur.strict (N:=N) (by omega) e).1
  rw [observed,div_eq_iff hs.ne',div_eq_iff (sq_pos_of_ne_zero hz).ne',
    neg_eq_iff_eq_neg,show -(q*schurCost i j N*t^2) = -q*t^2*schurCost i j N by ring]
  constructor
  · intro he
    rw [← he,Real.exp_log hv]
  intro he
  rw [he,Real.log_exp]

end ChargeLimit.BoxLaw
