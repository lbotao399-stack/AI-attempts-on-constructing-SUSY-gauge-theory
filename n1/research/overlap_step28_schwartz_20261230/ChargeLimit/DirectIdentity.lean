import ChargeLimit.DirectChannel
import ChargeLimit.DirectPair

/-! Algebraic restoration of the full classical term in both channels, also at the removable value. -/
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
namespace Channel
variable (p : Channel)

lemma uncenter (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :
    β * (p.secant β c i j N t - schurCost i j N) / wilsonCost N =
      p.measured β c i j N t + β * ((classicalPair i j N t - schurCost i j N) / wilsonCost N) := by
  by_cases ht : t = 0
  · subst t
    cases p <;> simp only [secant,if_true,curvature,measured,measuredSigned,measuredGauge,
      paired,wilsonAt,signedAt,Fluctuation.shift,Fluctuation.signedShift,classicalPair,
      schurCost] <;> ring
  cases p <;> simp only [secant,if_neg ht,rate,measured,measuredSigned,measuredGauge,paired,
    wilsonAt,signedAt,Fluctuation.rateShift,Fluctuation.signedRateShift,classicalPair] <;> ring

lemma relative (n₀ : 4 ≤ N.val) (e : i ≠ j) (β : ℝ) (c : SU2 → ℝ) (t : ℝ) :
    β * (p.secant β c i j N t / schurCost i j N - 1) =
      β * (p.secant β c i j N t - schurCost i j N) / wilsonCost N *
        (wilsonCost N / schurCost i j N) := by
  have hw := (Screening.cost_pos (N:=N) (by omega)).ne'
  have hs := (AxialSchur.strict (N:=N) (by omega) e).1.ne'
  field_simp

end Channel

end ChargeLimit.BoxLaw
