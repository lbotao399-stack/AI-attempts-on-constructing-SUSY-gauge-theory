import ChargeLimit.DirectDensity
import ChargeLimit.DirectIdentity

/-! Bound the total response in Wilson units before changing the denominator to the intrinsic coarse cost. -/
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

theorem restored (h : FiniteReadings c C δ B K) (n₀ : 4 ≤ N.val)
    (hb : C * Real.log N.val ≤ β) (ht : |t| * (N.val:ℝ)^2 ≤ δ) (e : i ≠ j)
    (hc : |(classicalPair i j N t - schurCost i j N) / wilsonCost N| ≤ M * (|t| * N.val)^2) :
    |β * (p.secant β c i j N t - schurCost i j N) / wilsonCost N -
      p.slope * Real.log N.val| ≤
      B + K * (|t| * (N.val:ℝ)^3)^2 + β * M * (|t| * N.val)^2 := by
  have hp := zero_le_one.trans (h n₀ hb ht).1
  rw [uncenter,add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (p.measurement h n₀ hb ht e) ?_)
  rw [abs_mul,abs_of_nonneg hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc hp

end Channel

end ChargeLimit.BoxLaw
